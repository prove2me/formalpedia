-- Prove2me | Theorems.hex_9e.hex_78.Thm_CohnElkies_stripRegularizedHolomorphicPoissonKernel_of_nonneg
-- name    : CohnElkies.stripRegularizedHolomorphicPoissonKernel_of_nonneg
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-10-19T10:56:52.291105+00:00
-- url     : https://prove2.me/theorems/9e78bcf8-b067-4068-837d-f91ce02f3159
-- title:
--   CohnElkies.stripRegularizedHolomorphicPoissonKernel_of_nonneg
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

theorem CohnElkies.stripRegularizedHolomorphicPoissonKernel_of_nonneg
    {ℓ : ℝ} (hℓ : 0 < ℓ) {z : ℂ}
    (hz : z ∈ Complex.im ⁻¹' Ioo (-ℓ) ℓ)
    {y : ℝ} (hy : 0 ≤ y) :
    stripRegularizedHolomorphicPoissonKernel ℓ z y =
      Complex.I * stripSchwarzExponential ℓ z y /
        (2 * (ℓ : ℂ) * (stripSchwarzExponential ℓ z y - 1)) := by sorry
