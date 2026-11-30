-- Prove2me | Theorems.hex_5b.hex_32.Thm_RMT_sum_sq_bilinear_coeff_eq_norm_mul
-- name    : RMT.sum_sq_bilinear_coeff_eq_norm_mul
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T13:29:41.483858+00:00
-- url     : https://prove2.me/theorems/5b322927-345a-56c5-af84-4cd2a8100e77
-- title:
--   RMT: sum sq bilinear coeff eq norm mul
-- statement:
--   The RMT construction uses the sum sq bilinear coeff eq norm mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/RMT/Basic.lean#L1924-L1947
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/RMT/Basic.lean#L1924-L1947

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

theorem RMT.sum_sq_bilinear_coeff_eq_norm_mul {m n : ℕ}
    (x : EuclideanSpace ℝ (Fin n)) (y : EuclideanSpace ℝ (Fin m)) :
    (∑ p : Fin m × Fin n, (x p.2 * y p.1) ^ 2) = ‖x‖ ^ 2 * ‖y‖ ^ 2 := by sorry
