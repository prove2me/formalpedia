-- Prove2me | Theorems.hex_7a.hex_82.Thm_Renaud2019_Parisian_Bridges_poissonNegativeSectionSurvival
-- name    : Renaud2019.Parisian.Bridges.poissonNegativeSectionSurvival
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T23:46:58.436887+00:00
-- url     : https://prove2.me/theorems/7a821874-1072-52cb-afe3-eaa6fb719044
-- title:
--   Poisson survival equals the negative occupation discount
-- statement:
--   For a fixed measurable surplus path and locally finite ordered Poisson observation clock, survival up to a time is the void event on the negative part of the time interval. The rate-p void identity yields the exponential of minus p times occupation.
-- source:
--   Renaud (2019), Section 2–4: exponential Parisian killing; https://arxiv.org/abs/1906.05076.

import Definitions.hex_52.hex_ce.Def_Renaud2019_Parisian_Model

open MeasureTheory ProbabilityTheory Filter Set AvramDividend.Classical Renaud2019.Parisian
open scoped NNReal ENNReal Topology

theorem Renaud2019.Parisian.Bridges.poissonNegativeSectionSurvival {Ω Ξ : Type*} [MeasurableSpace Ξ]
    (Q : Measure Ξ) (p : ℝ) (T : ℕ → Ξ → ℝ≥0)
    (hT : IsPoissonClock Q p T)
    (U : ℝ≥0 → Ω → ℝ) (ω : Ω)
    (hU : Measurable (fun t : ℝ≥0 => U t ω)) (s : ℝ≥0) :
    Q {η | (s : ℝ≥0∞) < poissonRuin U T ω η} =
      ENNReal.ofReal (Real.exp (-p*(negativeOccupation U s ω).toReal)) := by sorry
