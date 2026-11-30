-- Prove2me | Theorems.hex_d9.hex_e1.Thm_CohnElkies_lowerGammaBoundaryLog_halfInteger_scaled
-- name    : CohnElkies.lowerGammaBoundaryLog_halfInteger_scaled
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-10-19T10:57:01.402116+00:00
-- url     : https://prove2.me/theorems/d9e1d09c-595b-4b8d-8e3d-39ebcf8e93ad
-- title:
--   CohnElkies.lowerGammaBoundaryLog_halfInteger_scaled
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
open Filter MeasureTheory Metric Set
open scoped ENNReal Interval Topology

theorem CohnElkies.lowerGammaBoundaryLog_halfInteger_scaled
    (k : ℕ) {ℓ R T : ℝ}
    (hℓeq : ℓ = (k : ℝ) + 1 / 2)
    (hR : 0 < R) (hT : T ≠ 0) :
    lowerGammaBoundaryLog ℓ R (ℓ * T) =
      ℓ * Real.log (Real.pi * R ^ 2 / ℓ) -
        ∑ j ∈ Finset.range k,
          lowerRiemannLog T (((j : ℝ) + 1 / 2) / ℓ) +
        (1 / 2 : ℝ) *
          Real.log (lowerCoth (Real.pi * ℓ * |T| / 2)) -
        (1 / 2 : ℝ) * Real.log (|T| / 2) := by sorry
