-- Prove2me | Theorems.hex_c9.hex_4c.Thm_CohnElkies_saddleNegative_factorialTail_le_majorant
-- name    : CohnElkies.saddleNegative_factorialTail_le_majorant
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-10-19T10:56:56.845665+00:00
-- url     : https://prove2.me/theorems/c94ce21b-f70b-40b6-a2dc-c7df055ec2ec
-- title:
--   CohnElkies.saddleNegative_factorialTail_le_majorant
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
open Filter Set MeasureTheory
open scoped Topology BigOperators

theorem CohnElkies.saddleNegative_factorialTail_le_majorant
    {C ℓ y : ℝ}
    (hy : 0 ≤ y)
    (hyupper : y ≤ Real.log ℓ / 8 + C) :
    Real.exp y *
      (y ^ saddleSmallResidueTruncation ℓ /
        ((saddleSmallResidueTruncation ℓ).factorial : ℝ)) ≤
      2 * saddleSmallResidueTailMajorant C ℓ := by sorry
