-- Prove2me | Theorems.hex_58.hex_ee.Thm_CohnElkies_poissonLogistic_characteristic_of_ne_zero
-- name    : CohnElkies.poissonLogistic_characteristic_of_ne_zero
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-10-19T10:56:54.348956+00:00
-- url     : https://prove2.me/theorems/58eeee2f-aaf9-4188-aca3-e4ed7800db0d
-- title:
--   CohnElkies.poissonLogistic_characteristic_of_ne_zero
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

theorem CohnElkies.poissonLogistic_characteristic_of_ne_zero
    {t : ℝ} (ht : t ≠ 0) :
    (∫ u : ℝ,
      (poissonLogisticDensity u : ℂ) *
        Complex.exp
          (Complex.I * (t : ℂ) * (u : ℂ))) =
      ((t / Real.sinh t : ℝ) : ℂ) := by sorry
