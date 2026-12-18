-- Prove2me | Theorems.hex_d8.hex_d6.Thm_SteeringCondExp_lemma_7
-- name    : SteeringCondExp.lemma_7
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T05:34:21.55016+00:00
-- url     : https://prove2.me/theorems/d8d67228-1aa4-5eac-895a-42b20e28dc85
-- title:
--   Lemma 7 — the commutant $A'$ can steer $A$ relative to every state vector
-- statement:
--   Let $\Omega\in H$ be a state vector and $A\subset B(H)$ a von Neumann algebra. Then $A'$ can steer $A$ relative to $\Omega$ (Definition 6): every countable ensemble $\{\omega_{A,x}\}$ on $A$ with average $\omega_A=\langle\Omega,\cdot\,\Omega\rangle|_A$ is $\omega_{A,x}(a)=\langle\Omega,ab_x\Omega\rangle$ for a POVM $\{b_x\}\subset A'$.
--
--   Differences from the source:
--   - encoding: normal (ultraweakly continuous) positive functional on a von Neumann algebra → a ↦ Σ_n ⟨ξ_n, a ξ_n⟩ on the algebra, Σ_n ‖ξ_n‖² < ∞ (IsNormalPosOn); reason: standard characterization of normal positive functionals; Mathlib has no σ-weak topology; same functionals
--   - encoding: ensemble {ω_x} (finite or countably infinite index set) with Σ_x ω_x = ω → family over any countable type ι : Type with unconditional pointwise sums (HasSum) on the algebra; reason: for positive normal functionals pointwise and predual-norm convergence of the sum agree
--   - encoding: POVM Σ_x b_x = 1 → unconditional sum in the strong operator topology (Σ_x b_x v = v for all v); reason: for positive operators the paper’s sum is the strong limit of the partial sums
--   - encoding: state vector Ω and ω_Ω = ⟨Ω, · Ω⟩ → vecState Ω a = ⟪Ω, a Ω⟫_ℂ with ‖Ω‖ = 1; reason: Mathlib’s inner product is conjugate linear in the first slot, as the paper’s ⟨·,·⟩
-- source:
--   arXiv:2608.10783v1, Lemma 7, p. 14 (PDF page 14)

import Mathlib
import Definitions.hex_c2.hex_02.Def_SteeringCondExp_Operators

open scoped InnerProductSpace ComplexOrder

namespace SteeringCondExp

/-- Lemma 7 (arXiv:2608.10783v1, p. 14): for a state vector `Ω ∈ H` and a von Neumann algebra
`A ⊂ B(H)`, the commutant `A′` can steer `A` relative to `Ω`. -/
theorem lemma_7 {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [TopologicalSpace.SeparableSpace H]
    (A : VonNeumannAlgebra H) (Ω : H) (hΩ : ‖Ω‖ = 1) :
    CanSteer (A.commutant : Set (H →L[ℂ] H)) (A : Set (H →L[ℂ] H)) 1 (vecState Ω) := by sorry

end SteeringCondExp
