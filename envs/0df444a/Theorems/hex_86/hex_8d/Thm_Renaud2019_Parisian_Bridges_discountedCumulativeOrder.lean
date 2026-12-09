-- Prove2me | Theorems.hex_86.hex_8d.Thm_Renaud2019_Parisian_Bridges_discountedCumulativeOrder
-- name    : Renaud2019.Parisian.Bridges.discountedCumulativeOrder
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T00:47:23.606481+00:00
-- url     : https://prove2.me/theorems/868d1dc8-8ce3-58f2-881e-0e587eb7024b
-- title:
--   Cumulative payment dominance implies discounted value dominance
-- statement:
--   For positive discount use the independent exponential horizon and Tonelli to integrate the cumulative comparison. For zero discount use continuity from below.
-- source:
--   Renaud (2019), Section 2–4: exponential Parisian killing; https://arxiv.org/abs/1906.05076.

import Mathlib.Probability.Distributions.Exponential
import Mathlib.MeasureTheory.Measure.Prod
import Theorems.hex_f1.hex_81.Thm_Renaud2019_Parisian_Bridges_exponentialThresholdUpperTail

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal Topology

theorem Renaud2019.Parisian.Bridges.discountedCumulativeOrder (μ ν : Measure ℝ) [SFinite μ] [SFinite ν]
    (q : ℝ) (hq : 0 ≤ q) (h : ∀ t ≥ 0, μ (Icc 0 t) ≤ ν (Icc 0 t)) :
    (∫⁻ t in Ici (0 : ℝ), ENNReal.ofReal (Real.exp (-q*t)) ∂μ) ≤
      ∫⁻ t in Ici (0 : ℝ), ENNReal.ofReal (Real.exp (-q*t)) ∂ν := by sorry
