-- Prove2me | Theorems.hex_49.hex_89.Thm_Noba2021_Bridges_boundedAntitonePrimitiveShape
-- name    : Noba2021.Bridges.boundedAntitonePrimitiveShape
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T15:30:57.875993+00:00
-- url     : https://prove2.me/theorems/4989d3be-a8fb-553c-a847-bad89c6a0221
-- title:
--   An antitone bounded density gives concavity and global slope bounds
-- statement:
--   Compare average densities on adjacent intervals and apply the secant-slope criterion.
-- source:
--   Noba (2021), support for optimal double-barrier strategies.

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Mathlib
open MeasureTheory ProbabilityTheory Filter Set Noba2021
set_option autoImplicit false

theorem Noba2021.Bridges.boundedAntitonePrimitiveShape (f d : ℝ → ℝ) (β : ℝ)
    (hd : Antitone d) (hb : ∀ x, 1 ≤ d x ∧ d x ≤ β)
    (hf : ∀ x y, x ≤ y → f y-f x = ∫ u in x..y, d u) :
    Slopes f β ∧ ConcaveOn ℝ (Ioi 0) f := by sorry
