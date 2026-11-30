-- Prove2me | Theorems.hex_b3.hex_fb.Thm_CohnElkies_lowerWallis_arg_one_sub_I_mul
-- name    : CohnElkies.lowerWallis_arg_one_sub_I_mul
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-10-19T10:56:54.903436+00:00
-- url     : https://prove2.me/theorems/b3fb949d-8427-4b0f-a82f-e82b3669a5ab
-- title:
--   CohnElkies.lowerWallis_arg_one_sub_I_mul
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

theorem CohnElkies.lowerWallis_arg_one_sub_I_mul (u : ℝ) :
    Complex.arg (1 - Complex.I * (u : ℂ)) =
      -Real.arctan u := by sorry
