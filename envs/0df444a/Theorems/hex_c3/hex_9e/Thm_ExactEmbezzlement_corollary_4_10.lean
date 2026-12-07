-- Prove2me | Theorems.hex_c3.hex_9e.Thm_ExactEmbezzlement_corollary_4_10
-- name    : ExactEmbezzlement.corollary_4_10
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-07T09:27:30.388105+00:00
-- url     : https://prove2.me/theorems/c39e207b-8eaf-5620-8c8d-9f272b9c84f3
-- title:
--   Corollary 4.10 — type $\mathrm{III}_\lambda$ with $\lambda<1$ iff all $\ln\alpha_i/\ln\alpha_j$ are rational
-- statement:
--   Let $(R,\psi)$ be a monopartite exact embezzlement protocol for $\varphi$ in $(M,H)$, $N=W^*(\{R_{i0}\})$, $P\in N$, $P'\in N'$ the support projections of the marginal of $\psi$ on $N$ and $N'$, and $Q=PP'$.
--
--   1. If $\ln\alpha_i/\ln\alpha_j\in\mathbb Q$ for all $i,j$, then $QNQ$ is of type $\mathrm{III}_\lambda$ for some $\lambda\in(0,1)$.
--   2. If $\ln\alpha_i/\ln\alpha_j\notin\mathbb Q$ for some $i,j$, then $QNQ$ is of type $\mathrm{III}_1$.
--
--   Differences from the source:
--   - encoding: QNQ on QH → {QXQ : X ∈ N} as operators on QH = PH ∩ P′H; reason: P ∈ N, P′ ∈ N′ commute
-- source:
--   Harris, Self-testing of exact entanglement embezzlement, arXiv:2605.22713v2, Corollary 4.10, p. 27 (PDF page 27)

import Mathlib
import Definitions.hex_22.hex_7a.Def_ExactEmbezzlement_Protocol
import Definitions.hex_03.hex_1c.Def_ExactEmbezzlement_Support
import Definitions.hex_db.hex_34.Def_ExactEmbezzlement_Types

open scoped InnerProductSpace

namespace ExactEmbezzlement

/-- Corollary 4.10 (arXiv:2605.22713v2, p. 27): for a monopartite protocol, `N = W^*({R_{i0}})`,
`Q = PP'` (support projections on `N`, `N'`): (1) if `ln α_i / ln α_j ∈ ℚ` for all `i, j`, `QNQ` is
of type `III_λ` for some `λ ∈ (0, 1)`; (2) if `ln α_i / ln α_j ∉ ℚ` for some `i, j`, `QNQ` is of type
`III_1`. -/
theorem corollary_4_10 {d : ℕ} (φ : SchmidtState d) {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] (M : VonNeumannAlgebra H)
    (R : BlockMat d H) (ψ : H) (hR : IsMonopartite M φ R ψ) :
    ((∀ i j, ∃ q : ℚ, Real.log (φ.α i) / Real.log (φ.α j) = q) →
      ∃ lam ∈ Set.Ioo (0 : ℝ) 1,
        IsTypeIIIlam (compressSet (qSubspace (colAlg φ R) ψ) (colAlg φ R)) lam) ∧
    ((∃ i j, ∀ q : ℚ, Real.log (φ.α i) / Real.log (φ.α j) ≠ q) →
      IsTypeIIIlam (compressSet (qSubspace (colAlg φ R) ψ) (colAlg φ R)) 1) := by sorry

end ExactEmbezzlement
