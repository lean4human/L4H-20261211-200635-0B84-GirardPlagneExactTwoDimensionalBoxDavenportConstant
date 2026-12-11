import Mathlib

def wishpool_target_prop : Prop :=
  let total : ((Fin 2 → ℤ) →₀ ℕ) → (Fin 2 → ℤ) :=
    fun f => f.sum (fun v n => (n : ℤ) • v)
  let lengths : ℕ → Set ℕ := fun m =>
    {length | ∃ f : (Fin 2 → ℤ) →₀ ℕ,
      f ≠ 0 ∧
      (∀ v ∈ f.support, ∀ i : Fin 2, |v i| ≤ (m : ℤ)) ∧
      total f = 0 ∧
      (∀ g : (Fin 2 → ℤ) →₀ ℕ, g ≤ f → g ≠ 0 → g ≠ f → total g ≠ 0) ∧
      f.sum (fun _ n => n) = length}
  ∀ m : ℕ, 2 ≤ m →
    ∃ q maxLength : ℕ,
      IsLeast {p : ℕ | Nat.Prime p ∧ ¬ (p ∣ m)} q ∧
      IsGreatest (lengths m) maxLength ∧
      (maxLength : ℤ) = 4 * (m : ℤ) ^ 2 - (q : ℤ)
