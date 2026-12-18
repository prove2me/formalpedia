-- Prove2me | Theorems.hex_4f.hex_89.Thm_TargetingNoTransfers_region_cost_identity
-- name    : TargetingNoTransfers.region_cost_identity
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-17T19:55:36.847146+00:00
-- url     : https://prove2.me/theorems/4f8990a4-e971-5c6a-a5f2-1e5a4fec49dc
-- title:
--   The flux balance on one pure-option region
-- statement:
--   For strictly positive option quantities $q$ and arbitrary prices $c$, put $C=\sum_j c_j$, $X=c-C\theta$, $D=(\lambda-C)g+X\cdot\nabla_H g+g\,\mathrm{div}_H X$, and $B=g_{\rm tr}X\cdot\nu$. The balance on the region of good $i$ is
--   $$\int_{\Gamma_i}\theta_i D\,dm-\int_{\Gamma_i\cap\partial\Gamma}\theta_i B\,d\sigma=A_i-(Jc)_i.$$
--   The diagonal and off-diagonal interface terms are thus exactly the boundary contributions to the supply Jacobian.
-- source:
--   F. Tokarski, Targeting Without Transfers, https://arxiv.org/pdf/2602.00487v7, Appendix F.3, Step 2, p. 70, derivation of (20) before substituting the supply costs.

import Definitions.hex_16.hex_81.Def_TargetingNoTransfers_UtilitySpace
open TargetingNoTransfers MeasureTheory

theorem TargetingNoTransfers.region_cost_identity {N : ℕ} (P : Primitives N) (hP : P.Standing)
    (q : Pt N) (hq : ∀ i, 0 < q i) (c : Pt N) (i : Fin N) :
    let X := fun θ : Pt N => c - (∑ j, c j) • θ
    let D := fun θ => (P.lam θ - ∑ j, c j) * P.g θ +
      (dot (X θ) (P.grad θ) + P.g θ * divH X θ)
    let B := fun θ => P.tr θ * dot (X θ) (outerConormal θ)
    (∫ θ in region q i, θ i * D θ ∂volH N) -
      (∫ θ in region q i ∩ relBoundary N, θ i * B θ ∂surf N) =
        valueA P q i - ∑ j, matJ P q i j * c j := by sorry
