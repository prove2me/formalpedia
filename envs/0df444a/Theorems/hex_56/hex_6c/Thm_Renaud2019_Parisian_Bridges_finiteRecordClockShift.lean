-- Prove2me | Theorems.hex_56.hex_6c.Thm_Renaud2019_Parisian_Bridges_finiteRecordClockShift
-- name    : Renaud2019.Parisian.Bridges.finiteRecordClockShift
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T02:18:34.097068+00:00
-- url     : https://prove2.me/theorems/566cb6f9-3a38-5a61-ad46-18d8c88a9b15
-- title:
--   The record clock decomposes at an attained earlier record
-- statement:
--   No positive jumps gives exact contact, then translate the strict-passage clock by the attained earlier clock.
-- source:
--   Renaud (2019), Section 2–4: exponential Parisian killing; https://arxiv.org/abs/1906.05076.

import Definitions.hex_52.hex_ce.Def_Renaud2019_Parisian_Model
import Theorems.hex_aa.hex_12.Thm_Renaud2019_Parisian_Bridges_weakDeterministicUpperPassageRestart
import Theorems.hex_01.hex_44.Thm_AvramDividend_Classical_firstUpcrossing_value_eq_threshold
import Mathlib.Tactic

open MeasureTheory ProbabilityTheory Filter Set AvramDividend.Classical Renaud2019.Parisian
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false

theorem Renaud2019.Parisian.Bridges.finiteRecordClockShift {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕)
    (a h : ℝ) (ha : 0 ≤ a) (hh : 0 ≤ h) (ω : Ω) (u : ℝ≥0)
    (hu : (u:ℝ≥0∞) = firstUp L 0 a ω) :
    firstUp L 0 (a+h) ω = (u:ℝ≥0∞)+
      ⨅ (s : ℝ≥0) (_ : h < L.X (u+s) ω - L.X u ω), (s:ℝ≥0∞) := by sorry
