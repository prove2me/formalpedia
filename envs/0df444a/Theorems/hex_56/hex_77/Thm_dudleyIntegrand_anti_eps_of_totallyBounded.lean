-- Prove2me | Theorems.hex_56.hex_77.Thm_dudleyIntegrand_anti_eps_of_totallyBounded
-- name    : dudleyIntegrand_anti_eps_of_totallyBounded
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T11:53:50.012434+00:00
-- url     : https://prove2.me/theorems/567717dd-969c-52fb-b307-662ac949246d
-- title:
--   dudley Integrand anti eps of totally Bounded: dudley Integrand anti eps of totally Bounded
-- statement:
--   Dudley integrand is anti-monotone in epsilon for totally bounded sets.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/MetricEntropy.lean#L424-L427
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/MetricEntropy.lean#L424-L427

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

theorem dudleyIntegrand_anti_eps_of_totallyBounded {eps1 eps2 : ℝ} {s : Set A}
    (heps1 : 0 < eps1) (heps : eps1 ≤ eps2) (hs : TotallyBounded s) :
    dudleyIntegrand eps2 s ≤ dudleyIntegrand eps1 s := by sorry
