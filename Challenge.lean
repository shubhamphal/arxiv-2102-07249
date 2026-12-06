module

public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Effectual Topological Complexity of Antipodal Spheres (arXiv:2102.07249)

Challenge declarations for the conjecture of Cadavid-Aguilar, Gonzalez, Gutierrez, and
Ipanaque-Zapata (2021/2024) determining the reduced effectual topological complexity of every
antipodal sphere `S^n` (`n ≥ 1`).
-/

@[expose] public section

namespace Arxiv210207249

section
open scoped unitInterval

/-- The unit `n`-sphere in `(n + 1)`-dimensional real Euclidean space. -/
abbrev Sphere (n : ℕ) := Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1

/-- The antipodal orbit equivalence relation on `Sphere n`. -/
def antipodal (n : ℕ) : Setoid (Sphere n) where
  r x y := x.val = y.val ∨ x.val = -y.val
  iseqv := {
    refl := fun _ => Or.inl rfl
    symm := fun h => h.elim (fun e => Or.inl e.symm)
      fun e => Or.inr (neg_eq_iff_eq_neg.mp e.symm)
    trans := fun h₁ h₂ => h₁.elim
      (fun e₁ => h₂.elim (fun e₂ => Or.inl (e₁.trans e₂)) fun e₂ => Or.inr (e₁.trans e₂))
      (fun e₁ => h₂.elim (fun e₂ => Or.inr (e₁.trans (congr_arg Neg.neg e₂)))
        fun e₂ => Or.inl (e₁.trans ((congr_arg Neg.neg e₂).trans (neg_neg _))))
  }

/-- The antipodal orbit space (real projective space) `S^n / {±1}`. -/
abbrev Orbit (n : ℕ) := Quotient (antipodal n)

/-- Existence of an `(r + 1)`-set open effectual motion planner on `Sphere n`. -/
def HasPlanner (n r : ℕ) : Prop :=
  ∃ U : Fin (r + 1) → Set (Sphere n × Orbit n),
    (∀ z : Sphere n × Orbit n, ∃ i, z ∈ U i) ∧
      ∀ i, IsOpen (U i) ∧
        ∃ H : (U i × I) → Sphere n, Continuous H ∧
          ∀ z : U i,
            H (z, 0) = z.val.1 ∧ Quotient.mk (antipodal n) (H (z, 1)) = z.val.2

/-- A sphere `S^n` (`n ≥ 1`) admits an `(n + 1)`-set effectual motion planner (reduced
effectual topological complexity `n`) if and only if `n ∈ {1, 3, 7}`. -/
theorem hasPlanner_self_iff (n : ℕ) (hn : 1 ≤ n) :
    HasPlanner n n ↔ n = 1 ∨ n = 3 ∨ n = 7 := by
  sorry

/-- Positive resolution of the conjecture of Cadavid-Aguilar, Gonzalez, Gutierrez, and
Ipanaque-Zapata (2021/2024): for every `n ≥ 1`, the reduced effectual topological complexity
of the antipodal sphere `S^n` equals `n` if `n ∈ {1, 3, 7}` and `n + 1` otherwise. -/
theorem arxiv_2102_07249 :
    ∀ n : ℕ, 1 ≤ n →
      IsLeast {r : ℕ | HasPlanner n r}
        (n + if n = 1 ∨ n = 3 ∨ n = 7 then 0 else 1) := by
  sorry

end

end Arxiv210207249

end
