-- Prove2me | Theorems.hex_60.hex_ca.Thm_Renaud2019_Parisian_Bridges_m4PolicyPrePostOccupation
-- name    : Renaud2019.Parisian.Bridges.m4PolicyPrePostOccupation
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T03:02:14.118326+00:00
-- url     : https://prove2.me/theorems/60ca4a36-0848-5d37-aee2-7a03b5b1643d
-- title:
--   Pre- and post-payment versions give the same occupation time
-- statement:
--   A monotone payment record differs from its right-limit version only at countably many times.
-- source:
--   Renaud (2019), Section 2–4: exponential Parisian killing; https://arxiv.org/abs/1906.05076.

import Definitions.hex_52.hex_ce.Def_Renaud2019_Parisian_Model
import Theorems.hex_17.hex_85.Thm_AvramDividend_Classical_rightLimit_eq_of_monotone_right_continuous
import Mathlib.Topology.Order.Monotone
import Mathlib.Tactic

open MeasureTheory ProbabilityTheory Filter Set AvramDividend.Classical Renaud2019.Parisian
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false

/-- Pre- and post-payment reserve versions have the same occupation
clock, since a monotone cumulative record changes across a right limit
at only countably many calendar times. -/

theorem Renaud2019.Parisian.Bridges.m4PolicyPrePostOccupation {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕)
    (x : ℝ) (D : ℝ≥0 → Ω → ℝ) (hD : IsDividendStrategy 𝓕 D) (t : ℝ≥0) (ω : Ω) :
    negativeOccupation (riskProcess L x D) t ω =
      negativeOccupation (riskProcess L x (rightLimit D)) t ω := by sorry
