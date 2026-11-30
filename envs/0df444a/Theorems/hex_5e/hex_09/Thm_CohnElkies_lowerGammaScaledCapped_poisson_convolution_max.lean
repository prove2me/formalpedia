-- Prove2me | Theorems.hex_5e.hex_09.Thm_CohnElkies_lowerGammaScaledCapped_poisson_convolution_max
-- name    : CohnElkies.lowerGammaScaledCapped_poisson_convolution_max
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-10-19T10:57:01.402116+00:00
-- url     : https://prove2.me/theorems/5e0959e3-3678-452d-99cb-1258e265d4bb
-- title:
--   CohnElkies.lowerGammaScaledCapped_poisson_convolution_max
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

theorem CohnElkies.lowerGammaScaledCapped_poisson_convolution_max
    {d : ℕ} (hd : 2 ≤ d) {c D σ : ℝ}
    (hc : 0 < c)
    (hbelow : -1 < σ) (habove : σ < 1) (s : ℝ) :
    (∫ Y : ℝ, stripPoissonKernel σ (s - Y) *
      lowerGammaBoundaryCapped ((d : ℝ) / 2)
        (c * Real.sqrt d) D (((d : ℝ) / 2) * Y)) ≤
      ∫ Y : ℝ, stripPoissonKernel σ (0 - Y) *
        lowerGammaBoundaryCapped ((d : ℝ) / 2)
          (c * Real.sqrt d) D (((d : ℝ) / 2) * Y) := by sorry
