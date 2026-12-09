-- Prove2me | Theorems.hex_8c.hex_9d.Thm_Renaud2019_Parisian_Bridges_m4ShiftedPaidLevelInverse
-- name    : Renaud2019.Parisian.Bridges.m4ShiftedPaidLevelInverse
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T03:13:11.656646+00:00
-- url     : https://prove2.me/theorems/8c9dadba-3e58-5a72-abc3-3fdc32231b54
-- title:
--   Shifted paid level inverse
-- statement:
--   If no level y≥0 is paid before recovery, absolute payout clocks are exactly the recovery time plus their clocks relative to recovery.
-- source:
--   Renaud (2019), Section 2–4: exponential Parisian killing; https://arxiv.org/abs/1906.05076.

import Mathlib.Data.ENNReal.Operations
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Tactic

open Filter Set
open scoped NNReal ENNReal Topology
set_option autoImplicit false

/-- If no level y≥0 is paid before recovery, absolute payout clocks are
exactly the recovery time plus their clocks relative to recovery. -/

theorem Renaud2019.Parisian.Bridges.m4ShiftedPaidLevelInverse (A : ℝ≥0 → ℝ) (s : ℝ≥0) (y : ℝ)
    (hBefore : ∀ t < s, A t ≤ y) :
    (⨅ (t : ℝ≥0) (_ : y < A t), (t:ℝ≥0∞)) =
      (s:ℝ≥0∞)+(⨅ (u : ℝ≥0) (_ : y < A (s+u)), (u:ℝ≥0∞)) := by sorry
