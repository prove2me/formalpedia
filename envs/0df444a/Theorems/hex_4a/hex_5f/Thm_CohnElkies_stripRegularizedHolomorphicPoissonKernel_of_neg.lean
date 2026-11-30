-- Prove2me | Theorems.hex_4a.hex_5f.Thm_CohnElkies_stripRegularizedHolomorphicPoissonKernel_of_neg
-- name    : CohnElkies.stripRegularizedHolomorphicPoissonKernel_of_neg
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-10-19T10:56:52.291105+00:00
-- url     : https://prove2.me/theorems/4a5f3183-b304-4bf0-acc9-a92ce485a85c
-- title:
--   CohnElkies.stripRegularizedHolomorphicPoissonKernel_of_neg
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

theorem CohnElkies.stripRegularizedHolomorphicPoissonKernel_of_neg
    {ℓ : ℝ} (hℓ : 0 < ℓ) {z : ℂ}
    (hz : z ∈ Complex.im ⁻¹' Ioo (-ℓ) ℓ)
    {y : ℝ} (hy : y < 0) :
    stripRegularizedHolomorphicPoissonKernel ℓ z y =
      Complex.I /
        (2 * (ℓ : ℂ) * (stripSchwarzExponential ℓ z y - 1)) := by sorry
