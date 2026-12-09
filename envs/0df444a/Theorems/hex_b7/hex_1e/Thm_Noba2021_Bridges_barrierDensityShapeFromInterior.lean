-- Prove2me | Theorems.hex_b7.hex_1e.Thm_Noba2021_Bridges_barrierDensityShapeFromInterior
-- name    : Noba2021.Bridges.barrierDensityShapeFromInterior
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T15:46:13.160488+00:00
-- url     : https://prove2.me/theorems/b71e2cf1-ee8a-5d99-9772-b0f9f9673224
-- title:
--   Global slope bounds and concavity from bounded antitone interior density
-- statement:
--   Join the exterior affine pieces, then apply secant comparisons to the whole value.
-- source:
--   Noba (2021), support for optimal double-barrier strategies.

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Theorems.hex_4f.hex_53.Thm_Noba2021_Bridges_affineExteriorGlue
import Theorems.hex_49.hex_89.Thm_Noba2021_Bridges_boundedAntitonePrimitiveShape
import Mathlib
open MeasureTheory ProbabilityTheory Filter Set Noba2021
set_option autoImplicit false

theorem Noba2021.Bridges.barrierDensityShapeFromInterior (f g : ℝ → ℝ) (a β : ℝ) (ha : 0 ≤ a) (hβ : 1 ≤ β)
    (hg : AntitoneOn g (Ioo 0 a))
    (hB : ∀ x ∈ Ioo 0 a, 1 ≤ g x ∧ g x ≤ β)
    (hlo : ∀ x ≤ 0, f x = f 0+β*x)
    (hhi : ∀ x ≥ a, f x = f a+x-a)
    (hfint : ∀ x ∈ Icc 0 a, f x-f 0 = ∫ u in (0:ℝ)..x, g u) :
    Slopes f β ∧ ConcaveOn ℝ (Ioi 0) f := by sorry
