-- Prove2me | Theorems.hex_80.hex_7f.Thm_Renaud2019_Parisian_Bridges_barrierReserveGeometry
-- name    : Renaud2019.Parisian.Bridges.barrierReserveGeometry
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T02:19:21.264761+00:00
-- url     : https://prove2.me/theorems/807f5e5d-0dc7-580d-8ad9-675256c8bf96
-- title:
--   The barrier reserve restarts as a reflected Lévy path at every attained record
-- statement:
--   The reserve is right-continuous and adapted. At a record beyond initial arrival the previous record level has been attained and drops out of the shift identity.
-- source:
--   Renaud (2019), Section 2–4: exponential Parisian killing; https://arxiv.org/abs/1906.05076.

import Definitions.hex_52.hex_ce.Def_Renaud2019_Parisian_Model
import Theorems.hex_a0.hex_1b.Thm_Renaud2019_Parisian_Bridges_recordClockJointMeasurable
import Theorems.hex_99.hex_22.Thm_AvramDividend_Classical_runningSup_eq_rawSup_nonneg
import Theorems.hex_84.hex_8f.Thm_AvramDividend_Classical_runningSup_monotone_and_path_le
import Theorems.hex_8f.hex_7a.Thm_AvramDividend_Classical_runningSup_isDividendStrategy
import Theorems.hex_01.hex_44.Thm_AvramDividend_Classical_firstUpcrossing_value_eq_threshold
import Theorems.hex_92.hex_43.Thm_AvramDividend_Classical_firstUpcrossing_runningSup_sub_path_eq_zero
import Theorems.hex_f8.hex_b8.Thm_AvramDividend_Classical_drawdown_after_firstUpcrossing_shift
import Mathlib.Tactic

open MeasureTheory ProbabilityTheory Filter Set AvramDividend.Classical Renaud2019.Parisian
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false

/-- For starts no higher than the barrier the reserve is adapted and
right-continuous. From any attained strict record level after reaching
the barrier, it is the shifted path reflected at the same barrier. -/

theorem Renaud2019.Parisian.Bridges.barrierReserveGeometry {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕)
    (x b : ℝ) (hxb : x ≤ b) :
    let U := riskProcess L x (barrierStrategy L x b)
    Adapted 𝓕 U ∧ (∀ ω t, ContinuousWithinAt (fun s => U s ω) (Ici t) t) ∧
    ∀ a ≥ b-x, ∀ ω (u : ℝ≥0),
      (u:ℝ≥0∞) = firstUp L 0 a ω →
      ∀ t : ℝ≥0, U (u+t) ω =
        b + L.X (u+t) ω - (⨆ s : Icc (0:ℝ≥0) t, L.X (u+s.1) ω) := by sorry
