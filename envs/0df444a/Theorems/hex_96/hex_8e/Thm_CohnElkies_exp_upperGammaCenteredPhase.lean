-- Prove2me | Theorems.hex_96.hex_8e.Thm_CohnElkies_exp_upperGammaCenteredPhase
-- name    : CohnElkies.exp_upperGammaCenteredPhase
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-10-19T10:56:58.736036+00:00
-- url     : https://prove2.me/theorems/968ed6d3-9ad3-4ff6-9dde-b5a7c0f67005
-- title:
--   CohnElkies.exp_upperGammaCenteredPhase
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
open scoped Topology BigOperators

theorem CohnElkies.exp_upperGammaCenteredPhase
    {ℓ η : ℝ} (hℓ : 0 < ℓ) (hη : 0 < η) (T : ℝ) :
    Complex.exp (upperGammaCenteredPhase ℓ η T) =
      (Complex.Gamma
          (((ℓ * η / 2 : ℝ) : ℂ) -
            Complex.I * ((ℓ * T / 2 : ℝ) : ℂ)) /
        (Real.Gamma (ℓ * η / 2) : ℂ)) *
        Complex.exp
          (Complex.I *
            ((ℓ * T / 2 *
              saddleDigamma (ℓ * η / 2) : ℝ) : ℂ)) := by sorry
