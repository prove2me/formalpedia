-- Prove2me | Theorems.hex_b7.hex_8c.Thm_CohnElkies_saddleSourceCosineQuadraticRemainder_eq
-- name    : CohnElkies.saddleSourceCosineQuadraticRemainder_eq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-10-19T10:56:58.09238+00:00
-- url     : https://prove2.me/theorems/b78c5c2f-6246-4809-97f5-d2820df27b8e
-- title:
--   CohnElkies.saddleSourceCosineQuadraticRemainder_eq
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
open scoped Topology

theorem CohnElkies.saddleSourceCosineQuadraticRemainder_eq
    (a u T : ℝ) :
    saddleSourceCosineQuadraticRemainder a u T =
      ((Real.exp (-(u * a)) / 2 : ℝ) : ℂ) *
        (upperImaginaryExp (a * T) - 1 -
          Complex.I * ((a * T : ℝ) : ℂ) +
            (((a * T) ^ 2 / 2 : ℝ) : ℂ)) +
      ((Real.exp (u * a) / 2 : ℝ) : ℂ) *
        (upperImaginaryExp (-(a * T)) - 1 -
          Complex.I * ((-(a * T) : ℝ) : ℂ) +
            (((-(a * T)) ^ 2 / 2 : ℝ) : ℂ)) := by sorry
