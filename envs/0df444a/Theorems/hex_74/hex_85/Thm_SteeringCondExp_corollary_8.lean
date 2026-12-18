-- Prove2me | Theorems.hex_74.hex_85.Thm_SteeringCondExp_corollary_8
-- name    : SteeringCondExp.corollary_8
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T05:35:22.236255+00:00
-- url     : https://prove2.me/theorems/7485a7e9-d0b4-553d-955b-9b9711314948
-- title:
--   Corollary 8 — steering an ensemble ⇔ extending it to $B'$ with average $\omega_{B'}$
-- statement:
--   Let $A,B\subset B(H)$ be commuting von Neumann algebras, $\Omega\in H$ a state vector and $\{\omega_{A,x}\}$ an ensemble on $A$ with $\sum_x\omega_{A,x}=\omega_A$. Then $B$ can steer $\{\omega_{A,x}\}$ relative to $\Omega$ if and only if there is an ensemble $\{\omega_{B',x}\}$ on $B'$ with $\omega_{B',x}|_A=\omega_{A,x}$ and $\sum_x\omega_{B',x}=\omega_{B'}$.
--
--   Differences from the source:
--   - encoding: normal (ultraweakly continuous) positive functional on a von Neumann algebra → a ↦ Σ_n ⟨ξ_n, a ξ_n⟩ on the algebra, Σ_n ‖ξ_n‖² < ∞ (IsNormalPosOn); reason: standard characterization of normal positive functionals; Mathlib has no σ-weak topology; same functionals
--   - encoding: ensemble {ω_x} (finite or countably infinite index set) with Σ_x ω_x = ω → family over any countable type ι : Type with unconditional pointwise sums (HasSum) on the algebra; reason: for positive normal functionals pointwise and predual-norm convergence of the sum agree
--   - encoding: POVM Σ_x b_x = 1 → unconditional sum in the strong operator topology (Σ_x b_x v = v for all v); reason: for positive operators the paper’s sum is the strong limit of the partial sums
--   - encoding: state vector Ω and ω_Ω = ⟨Ω, · Ω⟩ → vecState Ω a = ⟪Ω, a Ω⟫_ℂ with ‖Ω‖ = 1; reason: Mathlib’s inner product is conjugate linear in the first slot, as the paper’s ⟨·,·⟩
--   - encoding: functionals and maps defined on a von Neumann algebra → functions on B(H) whose values are constrained only on the algebra; reason: only the values on the algebra enter every clause; no instance changes
-- source:
--   arXiv:2608.10783v1, Corollary 8, p. 14 (PDF page 14)

import Mathlib
import Definitions.hex_c2.hex_02.Def_SteeringCondExp_Operators

open scoped InnerProductSpace ComplexOrder

namespace SteeringCondExp

/-- Corollary 8 (arXiv:2608.10783v1, p. 14): let `A, B ⊂ B(H)` be commuting von Neumann
algebras, `Ω ∈ H` a state vector and `{ω_{A,x}}` an ensemble on `A` with `Σ_x ω_{A,x} = ω_A`.
Then `B` can steer `{ω_{A,x}}` relative to `Ω` iff the ensemble extends to an ensemble
`{ω_{B′,x}}` on `B′` with `ω_{B′,x}|_A = ω_{A,x}` and `Σ_x ω_{B′,x} = ω_{B′}`. -/
theorem corollary_8 {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [TopologicalSpace.SeparableSpace H]
    (A B : VonNeumannAlgebra H) (hAB : A ≤ B.commutant) (Ω : H) (hΩ : ‖Ω‖ = 1)
    {ι : Type} [Countable ι] (ωA : ι → (H →L[ℂ] H) → ℂ)
    (hωA : IsEnsembleOn (A : Set (H →L[ℂ] H)) ωA (vecState Ω)) :
    SteersEnsemble (B : Set (H →L[ℂ] H)) (A : Set (H →L[ℂ] H)) 1 (vecState Ω) ωA ↔
      ∃ ωB : ι → (H →L[ℂ] H) → ℂ,
        IsEnsembleOn (B.commutant : Set (H →L[ℂ] H)) ωB (vecState Ω) ∧
          ∀ x, ∀ a ∈ A, ωB x a = ωA x a := by sorry

end SteeringCondExp
