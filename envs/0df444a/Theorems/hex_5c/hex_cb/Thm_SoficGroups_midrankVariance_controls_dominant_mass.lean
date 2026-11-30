-- Prove2me | Theorems.hex_5c.hex_cb.Thm_SoficGroups_midrankVariance_controls_dominant_mass
-- name    : SoficGroups.midrankVariance_controls_dominant_mass
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-10-19T10:56:19.999052+00:00
-- url     : https://prove2.me/theorems/5ccb98e7-87b3-48e9-b4c5-88a53c8beb65
-- title:
--   SoficGroups.midrankVariance_controls_dominant_mass
-- source:
--   https://github.com/openai/ten-proofs/tree/94bc0feb6a9ff12c7d31d6de640a725c9d43d2b6 | NonSoficGroup | external Lean 4.33.1 validation; bundle SHA256 e4e7c115f408742b878c14f4769b505077b1d17e709feeb80a84df8bd512b1c7

import Mathlib
import Definitions.hex_55.hex_eb.Def_NonSoficGroup
set_option autoImplicit true
noncomputable section
open SoficGroups
open Filter Topology
universe u v w
open scoped Pointwise commutatorElement symmDiff

theorem SoficGroups.midrankVariance_controls_dominant_mass
    (ps : List ℝ) (m : ℝ)
    (hsum : ps.sum = 1)
    (hpos : ∀ p ∈ ps, 0 ≤ p)
    (hdom : ∀ p ∈ ps, p ≤ m) :
    (1 - m) / 12 ≤ midrankVariance ps := by sorry
