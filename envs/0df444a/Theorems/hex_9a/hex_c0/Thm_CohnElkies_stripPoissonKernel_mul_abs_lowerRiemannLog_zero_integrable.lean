-- Prove2me | Theorems.hex_9a.hex_c0.Thm_CohnElkies_stripPoissonKernel_mul_abs_lowerRiemannLog_zero_integrable
-- name    : CohnElkies.stripPoissonKernel_mul_abs_lowerRiemannLog_zero_integrable
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-10-19T10:57:02.02251+00:00
-- url     : https://prove2.me/theorems/9ac0287f-a9e1-48b4-be7c-e8a7d9ccc181
-- title:
--   CohnElkies.stripPoissonKernel_mul_abs_lowerRiemannLog_zero_integrable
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

theorem CohnElkies.stripPoissonKernel_mul_abs_lowerRiemannLog_zero_integrable
    {σ : ℝ} (hbelow : -1 < σ) (habove : σ < 1) :
    Integrable (fun T : ℝ =>
      stripPoissonKernel σ T * |lowerRiemannLog T 0|) := by sorry
