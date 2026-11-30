-- Prove2me | Theorems.hex_98.hex_b4.Thm_RMT_upperTriangleQuadraticCoeff_variance_proxy_le
-- name    : RMT.upperTriangleQuadraticCoeff_variance_proxy_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T13:31:57.5344+00:00
-- url     : https://prove2.me/theorems/98b407cd-8a05-5213-adc9-0a7f9edb0d75
-- title:
--   RMT: upper Triangle Quadratic Coeff variance proxy le
-- statement:
--   The RMT construction uses the upper Triangle Quadratic Coeff variance proxy le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/RMT/Basic.lean#L2015-L2036
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/RMT/Basic.lean#L2015-L2036

import Definitions.hex_de.hex_10.Def_SLT_CoveringNumber
import Definitions.hex_20.hex_0e.Def_SLT_HansonWright
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Analysis.InnerProductSpace.Rayleigh
import Definitions.hex_37.hex_81.Def_SLT_RMT_Basic
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Real Filter
open scoped BigOperators NNReal Topology
noncomputable section
open RMT
variable {Ω : Type*} [MeasurableSpace Ω]
omit [MeasurableSpace Ω]

theorem RMT.upperTriangleQuadraticCoeff_variance_proxy_le {n : ℕ}
    {x : EuclideanSpace ℝ (Fin n)} (hx : ‖x‖ ≤ 1) (K : ℝ) :
    (((∑ p : UpperTriangleIndex n,
      Real.toNNReal (upperTriangleQuadraticCoeff x p ^ 2) *
        Real.toNNReal (K ^ 2)) : ℝ≥0) : ℝ) ≤ (2 * K) ^ 2 := by sorry
