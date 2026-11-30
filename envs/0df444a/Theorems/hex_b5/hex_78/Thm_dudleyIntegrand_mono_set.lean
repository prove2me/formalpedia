-- Prove2me | Theorems.hex_b5.hex_78.Thm_dudleyIntegrand_mono_set
-- name    : dudleyIntegrand_mono_set
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T11:54:40.376512+00:00
-- url     : https://prove2.me/theorems/b57850c6-a31e-52da-994e-ea3d94db7784
-- title:
--   dudley Integrand mono set: dudley Integrand mono set
-- statement:
--   Dudley integrand is monotone in the set.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/MetricEntropy.lean#L452-L455
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/MetricEntropy.lean#L452-L455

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

theorem dudleyIntegrand_mono_set {eps : ℝ} {s₁ s₂ : Set A}
    (hsub : s₁ ⊆ s₂) (hfin : coveringNumber eps s₂ < ⊤) :
    dudleyIntegrand eps s₁ ≤ dudleyIntegrand eps s₂ := by sorry
