-- Prove2me | Theorems.hex_b8.hex_10.Thm_SteeringCondExp_proposition_19
-- name    : SteeringCondExp.proposition_19
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T05:38:08.087021+00:00
-- url     : https://prove2.me/theorems/b8104d27-19d4-53a4-a3e2-a9a28231cdb0
-- title:
--   Proposition 19 — two-way steering relative to one state ⇔ Haag duality and purity
-- statement:
--   Let $A,B\subset B(H)$ be commuting factors with $A\vee B=B(H)$ and $\omega$ a normal state on $B(H)$. Then $A$ and $B$ can steer each other relative to $\omega$ if and only if $A=B'$ and $\omega$ is a pure state.
--
--   Differences from the source:
--   - encoding: normal (ultraweakly continuous) positive functional on a von Neumann algebra → a ↦ Σ_n ⟨ξ_n, a ξ_n⟩ on the algebra, Σ_n ‖ξ_n‖² < ∞ (IsNormalPosOn); reason: standard characterization of normal positive functionals; Mathlib has no σ-weak topology; same functionals
--   - encoding: ensemble {ω_x} (finite or countably infinite index set) with Σ_x ω_x = ω → family over any countable type ι : Type with unconditional pointwise sums (HasSum) on the algebra; reason: for positive normal functionals pointwise and predual-norm convergence of the sum agree
--   - encoding: POVM Σ_x b_x = 1 → unconditional sum in the strong operator topology (Σ_x b_x v = v for all v); reason: for positive operators the paper’s sum is the strong limit of the partial sums
--   - encoding: A ∨ B = B(H) → A′ ∩ B′ = ℂ1 (GeneratesAll); reason: double commutant theorem: (A ∪ B)″ = B(H) iff (A ∪ B)′ = ℂ1
--   - encoding: ω a pure normal state → ω a vector state ⟨Ω, · Ω⟩ with ‖Ω‖ = 1; reason: the normal pure states of B(H) are exactly the vector states
-- source:
--   arXiv:2608.10783v1, Proposition 19, p. 18 (PDF page 18)

import Mathlib
import Definitions.hex_c2.hex_02.Def_SteeringCondExp_Operators

open scoped InnerProductSpace ComplexOrder

namespace SteeringCondExp

/-- Proposition 19 (arXiv:2608.10783v1, p. 18; = Theorem C (2)): let `A, B ⊂ B(H)` be commuting
factors with `A ∨ B = B(H)` and `ω` a normal state on `B(H)`. Then `A` and `B` can steer each
other relative to `ω` iff `A = B′` and `ω` is pure. -/
theorem proposition_19 {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [TopologicalSpace.SeparableSpace H]
    (A B : VonNeumannAlgebra H) (hAB : A ≤ B.commutant) (hA : IsFactor A) (hB : IsFactor B)
    (hgen : GeneratesAll A B) (ω : (H →L[ℂ] H) → ℂ) (hω : IsNormalStateOn Set.univ 1 ω) :
    (CanSteer (B : Set (H →L[ℂ] H)) (A : Set (H →L[ℂ] H)) 1 ω ∧
        CanSteer (A : Set (H →L[ℂ] H)) (B : Set (H →L[ℂ] H)) 1 ω) ↔
      (A = B.commutant ∧ ∃ Ω : H, ‖Ω‖ = 1 ∧ ∀ x, ω x = vecState Ω x) := by sorry

end SteeringCondExp
