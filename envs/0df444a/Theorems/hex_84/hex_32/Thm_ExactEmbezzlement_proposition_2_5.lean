-- Prove2me | Theorems.hex_84.hex_32.Thm_ExactEmbezzlement_proposition_2_5
-- name    : ExactEmbezzlement.proposition_2_5
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:23:54.518867+00:00
-- url     : https://prove2.me/theorems/8432bdef-6e8f-523d-9efb-7b9a9805e18b
-- title:
--   Proposition 2.5 — block characterization of bipartite exact embezzlement
-- statement:
--   Let $R\in M_d\otimes M$ and $T\in M'\otimes M_d$ be contractions and $\psi$ a unit vector. The following are equivalent:
--
--   1. $(R,T,\psi)$ exactly embezzles $\varphi$ in $(M,M',H)$;
--   2. $\langle R_{i0}T_{j0}\psi,\psi\rangle=\delta_{ij}\alpha_i$ for all $0\le i,j\le d-1$;
--   3. $R_{i0}T_{j0}\psi=\delta_{ij}\alpha_i\psi$ for all $0\le i,j\le d-1$.
--
--   Differences from the source: none.
-- source:
--   Harris, Self-testing of exact entanglement embezzlement, arXiv:2605.22713v2, Proposition 2.5, p. 7 (PDF page 7)

import Mathlib
import Definitions.hex_22.hex_7a.Def_ExactEmbezzlement_Protocol

open scoped InnerProductSpace

namespace ExactEmbezzlement

/-- Proposition 2.5 (arXiv:2605.22713v2, p. 7): for contractions `R ∈ M_d ⊗ M`, `T ∈ M' ⊗ M_d`
and a unit vector `ψ`, the following are equivalent: (1) `(R, T, ψ)` exactly embezzles `φ`;
(2) `⟨R_{i0} T_{j0} ψ, ψ⟩ = δ_ij α_i` for all `i, j`; (3) `R_{i0} T_{j0} ψ = δ_ij α_i ψ` for all `i, j`. -/
theorem proposition_2_5 {d : ℕ} (φ : SchmidtState d) {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] (M : VonNeumannAlgebra H)
    (R T : BlockMat d H) (ψ : H) (hR : ∀ i j, R i j ∈ M) (hT : ∀ i j, T i j ∈ M.commutant)
    (hRc : IsContraction R) (hTc : IsContraction T) (hψ : ‖ψ‖ = 1) :
    (IsBipartite M φ R T ψ ↔
      ∀ i j, marginal ψ (R i φ.zero * T j φ.zero) = if i = j then ((φ.α i : ℝ) : ℂ) else 0) ∧
    ((∀ i j, marginal ψ (R i φ.zero * T j φ.zero) = if i = j then ((φ.α i : ℝ) : ℂ) else 0) ↔
      ∀ i j, R i φ.zero (T j φ.zero ψ) = if i = j then ((φ.α i : ℝ) : ℂ) • ψ else 0) := by sorry

end ExactEmbezzlement
