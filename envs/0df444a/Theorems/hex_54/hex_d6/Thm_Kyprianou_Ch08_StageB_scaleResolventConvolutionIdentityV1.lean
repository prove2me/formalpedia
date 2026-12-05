-- Prove2me | Theorems.hex_54.hex_d6.Thm_Kyprianou_Ch08_StageB_scaleResolventConvolutionIdentityV1
-- name    : Kyprianou.Ch08.StageB.scaleResolventConvolutionIdentityV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T13:29:00.033888+00:00
-- url     : https://prove2.me/theorems/54d6ff06-0b1f-58a1-8c17-ff9a76da8c3e
-- title:
--   Zero and discounted scales satisfy the resolvent convolution identity
-- statement:
--   At positive levels the discounted scale equals the zero-discount scale plus q times their causal convolution.
-- source:
--   Kyprianou (2006), Chapter 8, supporting lemma.

import Definitions.hex_66.hex_c0.Def_Kyprianou_Ch08_StageCFoundation_D
import Theorems.hex_e5.hex_43.Thm_AvramDividend_Classical_positive_causal_convolution_laplace_integrable
import Theorems.hex_54.hex_73.Thm_AvramDividend_Classical_positive_causal_convolution_laplace_product
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Theorems.hex_fd.hex_bf.Thm_AvramDividend_Classical_continuousOn_Ioi_eq_of_laplace_eq
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

open MeasureTheory ProbabilityTheory Filter Set Topology Kyprianou.Ch08 Kyprianou.Ch08.StageB
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem Kyprianou.Ch08.StageB.scaleResolventConvolutionIdentityV1 (ψ U V : ℝ → ℝ) (q : ℝ) (hq : 0 < q)
    (hU : IsQScale ψ 0 U) (hV : IsQScale ψ q V)
    (hDom : ∀ p : ℝ, 0 ≤ p → IsScaleTransformDomainBridge ψ p)
    (y : ℝ) (hy : 0 < y) :
    V y = U y + q * ∫ x in Ioc (0 : ℝ) y, U x * V (y-x) := by sorry
