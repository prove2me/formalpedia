-- Prove2me | Theorems.hex_6e.hex_c3.Thm_ExactEmbezzlement_corollary_2_7
-- name    : ExactEmbezzlement.corollary_2_7
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:23:51.458455+00:00
-- url     : https://prove2.me/theorems/6ec36cf2-e175-56b4-881d-93039011f844
-- title:
--   Corollary 2.7 — unitary protocols intertwine the marginal states
-- statement:
--   Let $(R,T,\psi)$ be a bipartite exact embezzlement protocol for $\varphi$ in $(M,M',H)$ and $\rho(\varphi)=\sum_i\alpha_i^2E_{ii}\in M_d$.
--
--   1. If $R$ is unitary, then $R(\langle(\cdot)e_0,e_0\rangle\otimes\omega)R^*=\operatorname{Tr}(\rho(\varphi)\,\cdot)\otimes\omega$ on $M_d\otimes M$, i.e. for every $X=(X_{ab})\in M_d(M)$
--   $$\omega\Big(\sum_{a,b}R_{a0}^*X_{ab}R_{b0}\Big)=\sum_k\alpha_k^2\,\omega(X_{kk}).$$
--   2. If $T$ is unitary, then $T(\omega'\otimes\langle(\cdot)e_0,e_0\rangle)T^*=\omega'\otimes\operatorname{Tr}(\rho(\varphi)\,\cdot)$ on $M'\otimes M_d$, with the same formula for $T$, $\omega'$ and $Y\in M'\otimes M_d$.
--
--   Differences from the source:
--   - encoding: R(χ)R^* with (UχU^*)(X) = χ(U^*XU) (p. 10) → the explicit formula ω((R^*XR)_{00}) = ω(Σ_{a,b} R_{a0}^* X_{ab} R_{b0}) and (Tr(ρ(φ)·) ⊗ ω)(X) = Σ_k α_k² ω(X_kk); reason: evaluation of the two functionals of (2.9), (2.10) at X
-- source:
--   Harris, Self-testing of exact entanglement embezzlement, arXiv:2605.22713v2, Corollary 2.7, p. 10 (PDF page 10)

import Mathlib
import Definitions.hex_22.hex_7a.Def_ExactEmbezzlement_Protocol

open scoped InnerProductSpace

namespace ExactEmbezzlement

/-- Corollary 2.7 (arXiv:2605.22713v2, p. 10), with `ρ(φ) = Σ α_i² E_ii`. For `X ∈ M_d(M)`,
`(R(⟨(·)e_0, e_0⟩ ⊗ ω)R^*)(X) = ω((R^* X R)_{00}) = ω(Σ_{a,b} R_{a0}^* X_{ab} R_{b0})` and
`(Tr(ρ(φ)·) ⊗ ω)(X) = Σ_k α_k² ω(X_{kk})`; Bob's side is the same with `ω'` on `M' ⊗ M_d`. -/
theorem corollary_2_7 {d : ℕ} (φ : SchmidtState d) {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] (M : VonNeumannAlgebra H)
    (R T : BlockMat d H) (ψ : H) (h : IsBipartite M φ R T ψ) :
    (IsUnitaryBlock R → ∀ X : BlockMat d H, (∀ a b, X a b ∈ M) →
      marginal ψ (∑ a, ∑ b, star (R a φ.zero) * X a b * R b φ.zero) =
        ∑ k, ((φ.α k ^ 2 : ℝ) : ℂ) * marginal ψ (X k k)) ∧
    (IsUnitaryBlock T → ∀ Y : BlockMat d H, (∀ a b, Y a b ∈ M.commutant) →
      marginal ψ (∑ a, ∑ b, star (T a φ.zero) * Y a b * T b φ.zero) =
        ∑ k, ((φ.α k ^ 2 : ℝ) : ℂ) * marginal ψ (Y k k)) := by sorry

end ExactEmbezzlement
