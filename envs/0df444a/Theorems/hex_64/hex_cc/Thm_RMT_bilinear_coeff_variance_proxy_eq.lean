-- Prove2me | Theorems.hex_64.hex_cc.Thm_RMT_bilinear_coeff_variance_proxy_eq
-- name    : RMT.bilinear_coeff_variance_proxy_eq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T13:32:08.121924+00:00
-- url     : https://prove2.me/theorems/64cce70a-d0eb-54b4-b072-bc2bdeab0459
-- title:
--   RMT: bilinear coeff variance proxy eq
-- statement:
--   The RMT construction uses the bilinear coeff variance proxy eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/RMT/Basic.lean#L2086-L2105
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/RMT/Basic.lean#L2086-L2105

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

theorem RMT.bilinear_coeff_variance_proxy_eq {m n : ℕ}
    (x : EuclideanSpace ℝ (Fin n)) (y : EuclideanSpace ℝ (Fin m)) (K : ℝ) :
    (((∑ p : Fin m × Fin n,
      Real.toNNReal ((x p.2 * y p.1) ^ 2) * Real.toNNReal (K ^ 2)) : ℝ≥0) : ℝ) =
      K ^ 2 * ‖x‖ ^ 2 * ‖y‖ ^ 2 := by sorry
