-- Prove2me | Theorems.hex_4c.hex_93.Thm_CohnElkies_saddleSource_central_rpow_cube_div_sqrt
-- name    : CohnElkies.saddleSource_central_rpow_cube_div_sqrt
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-10-19T10:56:59.395342+00:00
-- url     : https://prove2.me/theorems/4c93b75f-25ed-4860-a260-eaf3c10cc248
-- title:
--   CohnElkies.saddleSource_central_rpow_cube_div_sqrt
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
open Filter Set MeasureTheory intervalIntegral
open scoped Topology

theorem CohnElkies.saddleSource_central_rpow_cube_div_sqrt
    {x : ℝ} (hx : 0 < x) :
    (x ^ (1 / 12 : ℝ)) ^ 3 / Real.sqrt x =
      x ^ (-(1 / 4 : ℝ)) := by sorry
