-- Prove2me | Theorems.hex_9b.hex_4e.Thm_Noba2021_Bridges_boundedAntitonePrimitiveGlobalShape
-- name    : Noba2021.Bridges.boundedAntitonePrimitiveGlobalShape
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T18:21:25.224068+00:00
-- url     : https://prove2.me/theorems/9b4e7a1c-6c60-5d89-821a-a5e8c99fef02
-- title:
--   Global concavity from a bounded antitone primitive density
-- statement:
--   The average density on adjacent intervals is ordered, giving global concavity, including the affine lower and upper regions.
-- source:
--   Noba (2021), support for optimal double-barrier strategies.

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Mathlib
open MeasureTheory ProbabilityTheory Filter Set Noba2021
set_option autoImplicit false

theorem Noba2021.Bridges.boundedAntitonePrimitiveGlobalShape (f d : ℝ → ℝ) (β : ℝ)
    (hd : Antitone d) (hb : ∀ x, 1 ≤ d x ∧ d x ≤ β)
    (hf : ∀ x y, x ≤ y → f y-f x = ∫ u in x..y, d u) :
    Slopes f β ∧ ConcaveOn ℝ univ f := by sorry
