-- Prove2me | Theorems.hex_84.hex_a3.Thm_CohnElkies_saddleSmallRadiusStarOrdinate_sourceScale
-- name    : CohnElkies.saddleSmallRadiusStarOrdinate_sourceScale
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-10-19T10:57:02.654547+00:00
-- url     : https://prove2.me/theorems/84a35aac-5514-4188-9944-ff009f65e597
-- title:
--   CohnElkies.saddleSmallRadiusStarOrdinate_sourceScale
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
open scoped FourierTransform SchwartzMap Topology

theorem CohnElkies.saddleSmallRadiusStarOrdinate_sourceScale
    {d : ℕ} (hd : 0 < d) (ε : ℝ)
    {u : ℝ}
    (hu : saddleSmallRadiusStarOrdinate ε d ≤ u) :
    Real.log ((d : ℝ) / 2) / 4 ≤
      ((d : ℝ) / 2) * (1 + u) := by sorry
