import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_3548

-- The point 6 (bits ![false, true, true, false]) is outside the relation but in its hull modulo 2: the coefficients
-- {0: 1, 3: 1, 5: 1} on the relation's points sum to 1 and give the point's coordinates.
theorem main_thm :
¬ (let rel : Finset (Fin 4 → Bool) :=
  Finset.univ.filter (fun p => ((∑ i : Fin 4, if p i = true then 2 ^ (i : Nat) else 0 : Nat) ∈ ({0, 3, 5, 10, 12, 15} : Finset Nat) ↔ (1 : Nat) = 1))
let bit : (k : Nat) → Bool → ZMod k := fun k v => if v then 1 else 0
let InHull : (k : Nat) → Finset (Fin 4 → Bool) → (Fin 4 → Bool) → Prop := fun k R x =>
  ∃ c : (Fin 4 → Bool) → ZMod k,
    (∑ p ∈ R, c p) = 1 ∧ ∀ i, (∑ p ∈ R, c p * bit k (p i)) = bit k (x i)
let hull : (k : Nat) → Finset (Fin 4 → Bool) → Finset (Fin 4 → Bool) := fun k R =>
  @Finset.filter (Fin 4 → Bool) (fun x => InHull k R x) (fun x => Classical.propDecidable (InHull k R x))
    Finset.univ
hull 2 rel = rel) := by
  intro h
  have hx := (Finset.ext_iff.mp h (![false, true, true, false] : Fin 4 → Bool)).mp
    ((@Finset.mem_filter _ _ (fun _ => Classical.propDecidable _) _ _).mpr ⟨Finset.mem_univ _, (fun p => match (∑ i : Fin 4, if p i = true then 2 ^ (i : Nat) else 0 : Nat) with | 0 => 1 | 3 => 1 | 5 => 1 | _ => 0 : (Fin 4 → Bool) → ZMod 2), by decide, by decide⟩)
  exact absurd hx (by decide)

end PEqualNP.Outside.L_lib_3548

theorem PEqualNP.Outside.L_lib_3548 :
¬ (let rel : Finset (Fin 4 → Bool) :=
  Finset.univ.filter (fun p => ((∑ i : Fin 4, if p i = true then 2 ^ (i : Nat) else 0 : Nat) ∈ ({0, 3, 5, 10, 12, 15} : Finset Nat) ↔ (1 : Nat) = 1))
let bit : (k : Nat) → Bool → ZMod k := fun k v => if v then 1 else 0
let InHull : (k : Nat) → Finset (Fin 4 → Bool) → (Fin 4 → Bool) → Prop := fun k R x =>
  ∃ c : (Fin 4 → Bool) → ZMod k,
    (∑ p ∈ R, c p) = 1 ∧ ∀ i, (∑ p ∈ R, c p * bit k (p i)) = bit k (x i)
let hull : (k : Nat) → Finset (Fin 4 → Bool) → Finset (Fin 4 → Bool) := fun k R =>
  @Finset.filter (Fin 4 → Bool) (fun x => InHull k R x) (fun x => Classical.propDecidable (InHull k R x))
    Finset.univ
hull 2 rel = rel) :=
  PEqualNP.Outside.L_lib_3548.main_thm
