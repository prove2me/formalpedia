-- Prove2me | Theorems.hex_af.hex_10.Thm_CohnElkies_exists_saddleSmallRadiusStar_coordinate_bound
-- name    : CohnElkies.exists_saddleSmallRadiusStar_coordinate_bound
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-10-19T10:56:56.845665+00:00
-- url     : https://prove2.me/theorems/af101a10-11bb-481a-a296-9894ab151969
-- title:
--   CohnElkies.exists_saddleSmallRadiusStar_coordinate_bound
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
open scoped Topology

theorem CohnElkies.exists_saddleSmallRadiusStar_coordinate_bound
    {ε : ℝ} (hε : 0 < ε)
    (horder : shortCutoff ε ≤ shortEndpoint ε) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ d : ℕ,
        8 < Real.log ((d : ℝ) / 2) →
          saddleSmallRadiusVariable ε
            (saddleSmallRadiusStar ε d) ≤
              Real.log ((d : ℝ) / 2) / 8 + C := by sorry
