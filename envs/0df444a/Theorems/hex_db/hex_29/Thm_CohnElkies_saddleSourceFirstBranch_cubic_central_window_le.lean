-- Prove2me | Theorems.hex_db.hex_29.Thm_CohnElkies_saddleSourceFirstBranch_cubic_central_window_le
-- name    : CohnElkies.saddleSourceFirstBranch_cubic_central_window_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-10-19T10:56:59.395342+00:00
-- url     : https://prove2.me/theorems/db2982ff-bb56-44d5-9b75-16fb0b0b137c
-- title:
--   CohnElkies.saddleSourceFirstBranch_cubic_central_window_le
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

theorem CohnElkies.saddleSourceFirstBranch_cubic_central_window_le
    {ε ℓ u T : ℝ}
    (hε : 0 < ε) (hεsmall : ε ≤ 1 / 4)
    (hℓ : 0 < ℓ)
    (hulower : -1 < u)
    (huupper : u ≤ 1 + ε / 2)
    (horder : shortCutoff ε ≤ shortEndpoint ε)
    (hmargin : ∀ a ∈ Icc (shortCutoff ε)
      (shortEndpoint ε), 0 ≤ shortMargin ε a)
    (hscale : 1 ≤ ℓ * (1 + u))
    (hT : |T| ≤ saddleSourceFirstBranchCentralRadius ε ℓ u) :
    (ℓ * upperSaddleThirdMoment ε ℓ (u - 1) / 6) *
        |T| ^ 3 ≤
      (saddleSourceFirstBranchThirdMomentCoefficient ε /
        (12 * ε * Real.sqrt (2 * ε))) *
          (ℓ * (1 + u)) ^ (-(1 / 4 : ℝ)) := by sorry
