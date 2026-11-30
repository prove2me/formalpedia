-- Prove2me | Theorems.hex_5c.hex_b5.Thm_RMT_centeredQuadraticForm_one_eq_norm_sq_sub_nat
-- name    : RMT.centeredQuadraticForm_one_eq_norm_sq_sub_nat
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T13:28:02.66248+00:00
-- url     : https://prove2.me/theorems/5cb50004-a1f2-5ec7-9016-74b39f3c0708
-- title:
--   RMT: centered Quadratic Form one eq norm sq sub nat
-- statement:
--   The RMT construction uses the centered Quadratic Form one eq norm sq sub nat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/RMT/Basic.lean#L2686-L2694
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/RMT/Basic.lean#L2686-L2694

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

theorem RMT.centeredQuadraticForm_one_eq_norm_sq_sub_nat {μ : Measure Ω} [IsProbabilityMeasure μ]
    {n : ℕ} {X : Fin n → Ω → ℝ}
    (hX_sq_int : ∀ i, Integrable (fun ω => X i ω ^ 2) μ)
    (hsecond : ∀ i, ∫ ω, X i ω ^ 2 ∂μ = 1) (ω : Ω) :
    HansonWright.centeredQuadraticForm μ (1 : Matrix (Fin n) (Fin n) ℝ) X ω =
      ‖HansonWright.randomVector X ω‖ ^ 2 - (n : ℝ) := by sorry
