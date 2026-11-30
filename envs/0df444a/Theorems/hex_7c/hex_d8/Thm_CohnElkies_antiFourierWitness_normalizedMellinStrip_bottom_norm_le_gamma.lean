-- Prove2me | Theorems.hex_7c.hex_d8.Thm_CohnElkies_antiFourierWitness_normalizedMellinStrip_bottom_norm_le_gamma
-- name    : CohnElkies.antiFourierWitness_normalizedMellinStrip_bottom_norm_le_gamma
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-10-19T10:56:52.959427+00:00
-- url     : https://prove2.me/theorems/7cd8355e-30dd-46aa-bb8c-acf84adfad0e
-- title:
--   CohnElkies.antiFourierWitness_normalizedMellinStrip_bottom_norm_le_gamma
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
open scoped FourierTransform Interval RealInnerProductSpace Topology

theorem CohnElkies.antiFourierWitness_normalizedMellinStrip_bottom_norm_le_gamma
    {d : ℕ} (hd : 0 < d) {R : ℝ} (hR : 0 < R)
    (w : AntiFourierWitness d R) (y : ℝ) (hy : y ≠ 0) :
    ‖normalizedRadialMellinStrip hd w.function R
        ((y : ℂ) -
          Complex.I * (((d : ℝ) / 2 : ℝ) : ℂ))‖ ≤
      Real.exp (lowerGammaBoundaryLog ((d : ℝ) / 2) R y) := by sorry
