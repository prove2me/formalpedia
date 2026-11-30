-- Prove2me | Theorems.hex_ac.hex_cc.Thm_CohnElkies_upperImaginaryExp_quadratic_remainder_norm_le
-- name    : CohnElkies.upperImaginaryExp_quadratic_remainder_norm_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-10-19T10:56:58.09238+00:00
-- url     : https://prove2.me/theorems/acccda57-81a4-4206-a4ac-af8b7ce83862
-- title:
--   CohnElkies.upperImaginaryExp_quadratic_remainder_norm_le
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
open Filter MeasureTheory Set intervalIntegral
open scoped Topology

theorem CohnElkies.upperImaginaryExp_quadratic_remainder_norm_le
    (x : ℝ) :
    ‖upperImaginaryExp x - 1 -
        Complex.I * (x : ℂ) +
          ((x ^ 2 / 2 : ℝ) : ℂ)‖ ≤
      |x| ^ 3 / 6 := by sorry
