-- Prove2me | Theorems.hex_d6.hex_a7.Thm_TargetingNoTransfers_green_cost_identity
-- name    : TargetingNoTransfers.green_cost_identity
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-17T19:55:36.752408+00:00
-- url     : https://prove2.me/theorems/d6a762aa-8f88-5fa1-b9d5-4a34ce0f079c
-- title:
--   Integration by parts for utility and arbitrary supply costs
-- statement:
--   Let $U$ be an implementable utility and let $c$ be any vector of supply prices. Put $C=\sum_j c_j$ and $X(\theta)=c-C\theta$. The welfare net of expenditure satisfies
--   $$\Phi(U)-c\cdot\Pi(U)=\int_\Gamma U[(\lambda-C)g+X\cdot\nabla_H g+g\,\mathrm{div}_H X]\,dm-\int_{\partial\Gamma}U\,g_{\rm tr}X\cdot\nu\,d\sigma.$$
--   Here the trace is used for the boundary integral. The identity gives the linear dependence on prices before the multiplier is identified.
-- source:
--   F. Tokarski, Targeting Without Transfers, https://arxiv.org/pdf/2602.00487v7, Appendix F.3, Step 1, pp. 69–70, and Theorem 5, p. 44, equation (27).

import Definitions.hex_16.hex_81.Def_TargetingNoTransfers_UtilitySpace
open TargetingNoTransfers MeasureTheory

theorem TargetingNoTransfers.green_cost_identity {N : ℕ} (P : Primitives N) (hP : P.Standing)
    (c : Pt N) (U : Pt N → ℝ) (hU : InUcal U) :
    let X := fun θ : Pt N => c - (∑ j, c j) • θ
    let D := fun θ => (P.lam θ - ∑ j, c j) * P.g θ +
      (dot (X θ) (P.grad θ) + P.g θ * divH X θ)
    let B := fun θ => P.tr θ * dot (X θ) (outerConormal θ)
    welfareU P U - dot c (supplyU P U) =
      (∫ θ in simplex N, U θ * D θ ∂volH N) - ∫ θ in relBoundary N, U θ * B θ ∂surf N := by sorry
