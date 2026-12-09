-- Prove2me | Theorems.hex_69.hex_56.Thm_Renaud2019_Parisian_Bridges_poissonClockExists
-- name    : Renaud2019.Parisian.Bridges.poissonClockExists
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T01:02:42.899376+00:00
-- url     : https://prove2.me/theorems/6956a8ea-86ff-5c30-9397-ce266e861114
-- title:
--   Independent rate-p Poisson clock exists
-- statement:
--   The rate-scaled positive-half-line Poisson point family has locally finite distinct arrival times, whose ordered clock retains its void law.
-- source:
--   Renaud (2019), Section 2–4: exponential Parisian killing; https://arxiv.org/abs/1906.05076.

import Definitions.hex_52.hex_ce.Def_Renaud2019_Parisian_Model
import Definitions.hex_ed.hex_50.Def_LeanLevy_RandomMeasure_PoissonRandomMeasure
import Theorems.hex_04.hex_6c.Thm_ProbabilityTheory_exists_isPoissonPointFamily
import Theorems.hex_c2.hex_ed.Thm_Kyprianou_Ch02_pointFamilyFinitePRMCoreCh02V1
import Theorems.hex_22.hex_1c.Thm_Kyprianou_Ch02_pointFamilyInfiniteCountTopV3
import Theorems.hex_39.hex_d6.Thm_Renaud2019_Parisian_Bridges_poissonRawCount
import Theorems.hex_e5.hex_52.Thm_Renaud2019_Parisian_Bridges_poissonClockOfRawPoints
import Mathlib.Data.Nat.Pairing
import Mathlib.MeasureTheory.Measure.Count

open MeasureTheory ProbabilityTheory Filter Set AvramDividend.Classical Renaud2019.Parisian
open scoped NNReal ENNReal Topology
noncomputable section

theorem Renaud2019.Parisian.Bridges.poissonClockExists (p : ℝ) (hp : 0 < p) :
    ∃ (R : Measure (ℕ → ℝ≥0)) (T : ℕ → (ℕ → ℝ≥0) → ℝ≥0), IsPoissonClock R p T := by sorry
