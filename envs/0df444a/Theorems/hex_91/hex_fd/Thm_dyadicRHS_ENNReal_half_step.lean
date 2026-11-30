-- Prove2me | Theorems.hex_91.hex_fd.Thm_dyadicRHS_ENNReal_half_step
-- name    : dyadicRHS_ENNReal_half_step
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T11:54:55.110003+00:00
-- url     : https://prove2.me/theorems/91fd3076-0858-5782-894c-d5c8701452b1
-- title:
--   dyadic RHS ENNReal half step: dyadic RHS ENNReal half step
-- statement:
--   Dyadic bound consistency: dyadicRHS(D/2, K) + (D/2)·f(D/2) = dyadicRHS(D, K+1).
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/MetricEntropy.lean#L709-L781
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/MetricEntropy.lean#L709-L781

import Definitions.hex_de.hex_10.Def_SLT_CoveringNumber
import Definitions.hex_12.hex_50.Def_SLT_MeasureInfrastructure
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Definitions.hex_9d.hex_b4.Def_SLT_MetricEntropy
set_option autoImplicit false
open Set Metric Real MeasureTheory
open scoped BigOperators ENNReal
noncomputable section
variable {A : Type*} [PseudoMetricSpace A]

theorem dyadicRHS_ENNReal_half_step {s : Set A} {D : ℝ} {K : ℕ}
    (hD : 0 < D) :
    dyadicRHS_ENNReal s (D / 2) K + ENNReal.ofReal (D / 2) * dudleyIntegrand (D / 2) s ≤
    dyadicRHS_ENNReal s D (K + 1) := by sorry
