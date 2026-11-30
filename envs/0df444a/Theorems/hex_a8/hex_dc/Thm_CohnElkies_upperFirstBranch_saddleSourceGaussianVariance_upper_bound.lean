-- Prove2me | Theorems.hex_a8.hex_dc.Thm_CohnElkies_upperFirstBranch_saddleSourceGaussianVariance_upper_bound
-- name    : CohnElkies.upperFirstBranch_saddleSourceGaussianVariance_upper_bound
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-10-19T10:56:58.736036+00:00
-- url     : https://prove2.me/theorems/a8dc5fe7-bf42-44c5-8222-b06a186cc621
-- title:
--   CohnElkies.upperFirstBranch_saddleSourceGaussianVariance_upper_bound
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
open scoped Topology

theorem CohnElkies.upperFirstBranch_saddleSourceGaussianVariance_upper_bound
    {ε ℓ u : ℝ}
    (hε : 0 < ε)
    (hℓ : 0 < ℓ)
    (hulower : -1 < u)
    (huupper : u ≤ 1 + ε / 2)
    (horder : shortCutoff ε ≤ shortEndpoint ε)
    (hmargin : ∀ a ∈ Icc (shortCutoff ε)
      (shortEndpoint ε), 0 ≤ shortMargin ε a)
    (hscale : 1 ≤ ℓ * (1 + u)) :
    saddleSourceGaussianVariance ε ℓ u ≤
      ((3 / 2 : ℝ) +
          (2 + ε / 2) *
            upperPositiveShellVariance ε (ε / 2)) /
        (1 + u) := by sorry
