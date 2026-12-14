-- Prove2me | Theorems.hex_b2.hex_d5.Thm_ExactEmbezzlement_theorem_2_12
-- name    : ExactEmbezzlement.theorem_2_12
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:25:31.313366+00:00
-- url     : https://prove2.me/theorems/b2d55e21-d6d0-509c-a105-dfe1942eb274
-- title:
--   Theorem 2.12 — monopartite embezzlement is a quasi-free Cuntz family
-- statement:
--   Let $\psi$ be a unit vector, $P$ the support projection of its marginal $\omega$ on $M$, and $R\in M_d\otimes M$ a contraction. Then $(R,\psi)$ exactly embezzles $\varphi$ in $(M,H)$ if and only if the operators $V_i=PR_{i0}^*P$ form $d$ Cuntz isometries in $PMP$ (unit $P$: $V_i^*V_i=P$, $\sum_iV_iV_i^*=P$) satisfying
--   $$\omega(V_iXV_j^*)=\delta_{ij}\alpha_i^2\,\omega(X)\qquad(X\in M).$$
--
--   Differences from the source: none.
-- source:
--   Harris, Self-testing of exact entanglement embezzlement, arXiv:2605.22713v2, Theorem 2.12, p. 14 (PDF page 14)

import Mathlib
import Definitions.hex_22.hex_7a.Def_ExactEmbezzlement_Protocol
import Definitions.hex_03.hex_1c.Def_ExactEmbezzlement_Support

open scoped InnerProductSpace

namespace ExactEmbezzlement

/-- Theorem 2.12 (arXiv:2605.22713v2, p. 14): for a contraction `R ∈ M_d ⊗ M` and a unit vector
`ψ` with support projection `P` of its marginal `ω` on `M`, `(R, ψ)` exactly embezzles `φ` iff
`V_i = P R_{i0}^* P` are `d` Cuntz isometries in `PMP` (unit `P`) with
`ω(V_i X V_j^*) = δ_ij α_i² ω(X)` for all `X ∈ M`. -/
theorem theorem_2_12 {d : ℕ} (φ : SchmidtState d) {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] (M : VonNeumannAlgebra H)
    (R : BlockMat d H) (ψ : H) (hR : ∀ i j, R i j ∈ M) (hRc : IsContraction R) (hψ : ‖ψ‖ = 1) :
    let P := supportProj (M : Set (H →L[ℂ] H)) ψ
    let V : Fin d → H →L[ℂ] H := fun i => P * star (R i φ.zero) * P
    IsMonopartite M φ R ψ ↔
      (∀ i, ∃ X ∈ M, V i = P * X * P) ∧ (∀ i, star (V i) * V i = P) ∧
        (∑ i, V i * star (V i) = P) ∧
        ∀ X ∈ M, ∀ i j, marginal ψ (V i * X * star (V j)) =
          if i = j then ((φ.α i ^ 2 : ℝ) : ℂ) * marginal ψ X else 0 := by sorry

end ExactEmbezzlement
