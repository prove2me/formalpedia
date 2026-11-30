-- Prove2me | Theorems.hex_51.hex_ab.Thm_CohnElkies_norm_scaled_fourierInv_le_integral_norm
-- name    : CohnElkies.norm_scaled_fourierInv_le_integral_norm
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-10-19T10:56:52.959427+00:00
-- url     : https://prove2.me/theorems/51abc278-41e7-432c-9df7-553eec70cb91
-- title:
--   CohnElkies.norm_scaled_fourierInv_le_integral_norm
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

theorem CohnElkies.norm_scaled_fourierInv_le_integral_norm (Z : ℝ → ℂ) (v : ℝ) :
    ‖((𝓕⁻ (fun ξ : ℝ => Z (2 * Real.pi * ξ)) : ℝ → ℂ) v)‖ ≤
      (2 * Real.pi)⁻¹ * ∫ s : ℝ, ‖Z s‖ := by sorry
