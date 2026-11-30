-- Prove2me | Theorems.hex_7b.hex_43.Thm_CohnElkies_integral_lowerWallisPhaseKernel
-- name    : CohnElkies.integral_lowerWallisPhaseKernel
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-10-19T10:56:54.903436+00:00
-- url     : https://prove2.me/theorems/7b43ff4e-ab1b-4de2-942a-9c239805125f
-- title:
--   CohnElkies.integral_lowerWallisPhaseKernel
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

theorem CohnElkies.integral_lowerWallisPhaseKernel (u : ℝ) :
    (∫ t : ℝ in Ioi 0, lowerWallisPhaseKernel u t) =
      1 + lowerEndpointPhase (2 * u) := by sorry
