-- Prove2me | Theorems.hex_c0.hex_5d.Thm_CohnElkies_stripSchwarzExponential_sub_one_norm_ge_exp_mul_sin
-- name    : CohnElkies.stripSchwarzExponential_sub_one_norm_ge_exp_mul_sin
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-10-19T10:56:52.291105+00:00
-- url     : https://prove2.me/theorems/c05d0bef-a9c8-4f5d-979c-f944e87e6b80
-- title:
--   CohnElkies.stripSchwarzExponential_sub_one_norm_ge_exp_mul_sin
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
open scoped Interval Topology

theorem CohnElkies.stripSchwarzExponential_sub_one_norm_ge_exp_mul_sin
    {ℓ : ℝ} (hℓ : 0 < ℓ) {z : ℂ}
    (hz : z ∈ Complex.im ⁻¹' Ioo (-ℓ) ℓ) (y : ℝ) :
    Real.exp (Real.pi * (z.re - y) / (2 * ℓ)) *
        Real.sin (Real.pi * (z.im + ℓ) / (2 * ℓ)) ≤
      ‖stripSchwarzExponential ℓ z y - 1‖ := by sorry
