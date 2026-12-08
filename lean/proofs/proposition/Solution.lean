-- trureturing-ref: 319003fd4fb142c40fd66dcc33ac1295944461b1
import Target
import D5.S3.Combinatorics.PriorityLattice.PrincipalIdeals

open D5.S3.Combinatorics.PriorityLattice

private def lilloRosasForestOrderIso (n : ℕ) :
    LilloRosasPriorityForest n ≃o PrincipalFilters.PriorityForest n where
  toFun forest := ⟨forest.parent, forest.increasing, forest.intervals⟩
  invFun forest := ⟨forest.parent, forest.increasing, forest.intervals⟩
  left_inv := by intro forest; cases forest; rfl
  right_inv := by intro forest; cases forest; rfl
  map_rel_iff' := by intro first second; rfl

private def lilloRosasPiOrderIso (n : ℕ) : LilloRosasPi n ≃o PrincipalFilters.Pi n :=
  (lilloRosasForestOrderIso n).withTopCongr

private def lilloRosasIicCongr {α β : Type*} [PartialOrder α] [PartialOrder β]
    (e : α ≃o β) (x : α) : Set.Iic x ≃o Set.Iic (e x) where
  toEquiv := Equiv.subtypeEquiv e.toEquiv (fun _ => e.le_iff_le.symm)
  map_rel_iff' := by intro _ _; exact e.le_iff_le

private theorem lilloRosasQualificationTransfer (n lower : ℕ) (x : LilloRosasPi n) :
    lilloRosasQualifies n lower x ↔
      ∃ m : ℕ, lower ≤ m ∧ m ≤ n ∧
        Nonempty (Set.Iic (lilloRosasPiOrderIso n x) ≃o PrincipalFilters.Pi m) := by
  constructor
  · rintro ⟨m, hl, hm, ⟨e⟩⟩
    exact ⟨m, hl, hm, ⟨((lilloRosasIicCongr (lilloRosasPiOrderIso n) x).symm.trans e).trans
      (lilloRosasPiOrderIso m)⟩⟩
  · rintro ⟨m, hl, hm, ⟨e⟩⟩
    exact ⟨m, hl, hm, ⟨((lilloRosasIicCongr (lilloRosasPiOrderIso n) x).trans e).trans
      (lilloRosasPiOrderIso m).symm⟩⟩

private theorem lilloRosasAllIdealsTransfer (n lower : ℕ) :
    Nat.card (LilloRosasAllIdeals n lower) =
      Nat.card {x : PrincipalFilters.Pi n // ∃ m : ℕ, lower ≤ m ∧ m ≤ n ∧
        Nonempty (Set.Iic x ≃o PrincipalFilters.Pi m)} :=
  Nat.card_congr (Equiv.subtypeEquiv (lilloRosasPiOrderIso n).toEquiv
    (lilloRosasQualificationTransfer n lower))

/-- The top generator is the only additional qualifying ideal. -/
private theorem lilloRosasRemoveTop (n lower : ℕ) (hl : lower ≤ n) :
    Nat.card (LilloRosasAllIdeals n lower) = Nat.card (LilloRosasProperIdeals n lower) + 1 := by
  classical
  have topQualifies : lilloRosasQualifies n lower ⊤ :=
    ⟨n, hl, le_rfl, ⟨OrderIso.IicTop⟩⟩
  let e : Option (LilloRosasProperIdeals n lower) ≃ LilloRosasAllIdeals n lower :=
    { toFun := fun x => match x with
        | none => ⟨⊤, topQualifies⟩
        | some y => ⟨y.1, y.2.2⟩
      invFun := fun x => if h : x.1 = ⊤ then none else some ⟨x.1, h, x.2⟩
      left_inv := by
        intro x
        cases x with
        | none => simp
        | some y => simp [y.2.1]
      right_inv := by
        intro x
        by_cases h : x.1 = ⊤
        · simp only [dite_eq_left h]
          exact Subtype.ext h.symm
        · simp only [dite_eq_right h] }
  rw [← Nat.card_congr e, Finite.card_option]

theorem wishpool_solution : wishpool_target_prop := by
  intro n hn
  obtain ⟨hAll, hPos⟩ := PrincipalIdeals.result n hn
  have h0 := lilloRosasAllIdealsTransfer n 0
  simp only [Nat.zero_le, true_and] at h0
  change Nat.card (LilloRosasAllIdeals n 0) = PrincipalIdeals.gamma n at h0
  rw [hAll] at h0
  have h1 := lilloRosasAllIdealsTransfer n 1
  change Nat.card (LilloRosasAllIdeals n 1) = PrincipalIdeals.gammaPos n at h1
  rw [hPos] at h1
  have hnm : n - 1 + 1 = n := Nat.sub_add_cancel hn
  have hbound : 2 * n ≤ n ^ 2 + 2 := by nlinarith [sq_nonneg (n - 1 : ℕ)]
  have hsub := Nat.sub_add_cancel hbound
  have hsq : n ^ 2 + 2 - 2 * n = (n - 1) ^ 2 + 1 := by nlinarith
  rw [hsq] at h1
  have hp0 := lilloRosasRemoveTop n 0 (Nat.zero_le n)
  have hp1 := lilloRosasRemoveTop n 1 hn
  exact ⟨by omega, by omega, h1, h0⟩
