-- Prove2me | Theorems.hex_67.hex_6b.Thm_CohnElkies_stripPoisson_integral_changeVariables
-- name    : CohnElkies.stripPoisson_integral_changeVariables
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-10-19T10:56:52.959427+00:00
-- url     : https://prove2.me/theorems/676b975f-0859-4efb-990b-6d1849ba9b00
-- title:
--   CohnElkies.stripPoisson_integral_changeVariables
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

theorem CohnElkies.stripPoisson_integral_changeVariables
    {ℓ : ℝ} (hℓ : 0 < ℓ) (σ s : ℝ) (h : ℝ → ℝ) :
    (∫ y : ℝ,
      stripPoissonKernel σ ((s - y) / ℓ) / ℓ * h y) =
      ∫ T : ℝ, stripPoissonKernel σ T * h (s - ℓ * T) := by sorry
