-- Prove2me | Theorems.hex_4d.hex_da.Thm_CohnElkies_sinc_quadratic_gap_nonneg
-- name    : CohnElkies.sinc_quadratic_gap_nonneg
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-10-19T10:56:50.637979+00:00
-- url     : https://prove2.me/theorems/4dda2a45-2f0a-44ad-9f10-5e66da3e4096
-- title:
--   CohnElkies.sinc_quadratic_gap_nonneg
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
open scoped ContDiff FourierTransform Interval RealInnerProductSpace Topology

theorem CohnElkies.sinc_quadratic_gap_nonneg {x : ℝ}
    (hx0 : 0 ≤ x) (hxhalf : x ≤ (1 / 2 : ℝ)) :
    (4 / 25 : ℝ) * x ^ 2 ≤ 1 - |Real.sinc x| := by sorry
