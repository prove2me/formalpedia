-- Prove2me | Theorems.hex_b8.hex_78.Thm_CohnElkies_lowerWallisPhaseKernel_abs_le_moment
-- name    : CohnElkies.lowerWallisPhaseKernel_abs_le_moment
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-10-19T10:56:54.348956+00:00
-- url     : https://prove2.me/theorems/b878933b-96f7-4814-b886-c758ca49f974
-- title:
--   CohnElkies.lowerWallisPhaseKernel_abs_le_moment
-- source:
--   https://github.com/openai/ten-proofs/tree/94bc0feb6a9ff12c7d31d6de640a725c9d43d2b6 | SpherePacking | external Lean 4.33.1 validation; bundle SHA256 ecca43e9570778e44777003bd5984d4ec94cd395fce5324c69b88ac50ad79ed2

import Mathlib
import Definitions.hex_6a.hex_34.Def_SpherePacking
set_option autoImplicit true
open CohnElkies
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 800000
noncomputable section
open Filter MeasureTheory Set
open scoped Interval Topology

theorem CohnElkies.lowerWallisPhaseKernel_abs_le_moment
    (u : ℝ) {t : ℝ} (ht : 0 < t) :
    |lowerWallisPhaseKernel u t| ≤ |u| + 1 := by sorry
