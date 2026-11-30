-- Prove2me | Theorems.hex_86.hex_25.Thm_CohnElkies_radialProfile_isBigO_rpow_two_zero
-- name    : CohnElkies.radialProfile_isBigO_rpow_two_zero
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-10-19T10:56:51.566518+00:00
-- url     : https://prove2.me/theorems/8625488a-907e-4b00-ad5a-3df3672375ec
-- title:
--   CohnElkies.radialProfile_isBigO_rpow_two_zero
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
open Asymptotics Filter Function MeasureTheory Metric Set
open scoped FourierTransform SchwartzMap Topology

theorem CohnElkies.radialProfile_isBigO_rpow_two_zero {d : ℕ}
    (hd : 0 < d) (f : TestFunction d) (hf : IsRadial f)
    (hzero : f (0 : Euclidean d) = 0) :
    radialProfile hd f =O[𝓝[>] (0 : ℝ)]
      (fun r : ℝ => r ^ (2 : ℝ)) := by sorry
