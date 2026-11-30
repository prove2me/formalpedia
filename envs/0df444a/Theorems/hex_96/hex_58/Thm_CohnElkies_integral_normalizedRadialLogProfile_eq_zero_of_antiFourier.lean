-- Prove2me | Theorems.hex_96.hex_58.Thm_CohnElkies_integral_normalizedRadialLogProfile_eq_zero_of_antiFourier
-- name    : CohnElkies.integral_normalizedRadialLogProfile_eq_zero_of_antiFourier
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-10-19T10:56:51.566518+00:00
-- url     : https://prove2.me/theorems/96589658-5f5e-4de8-b35e-79a64e9ea0ab
-- title:
--   CohnElkies.integral_normalizedRadialLogProfile_eq_zero_of_antiFourier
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
open Filter Function MeasureTheory Metric Set
open scoped FourierTransform SchwartzMap Topology ENNReal

theorem CohnElkies.integral_normalizedRadialLogProfile_eq_zero_of_antiFourier
    {d : ℕ} (hd : 0 < d) (g : TestFunction d)
    (hradial : IsRadial g)
    (hanti : (𝓕 g : TestFunction d) = -g)
    (hzero : g (0 : Euclidean d) = 0)
    {R : ℝ} (hR : 0 < R) :
    (∫ v : ℝ, normalizedRadialLogProfile hd g R v) = 0 := by sorry
