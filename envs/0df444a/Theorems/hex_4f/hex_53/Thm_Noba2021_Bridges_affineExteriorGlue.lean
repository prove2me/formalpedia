-- Prove2me | Theorems.hex_4f.hex_53.Thm_Noba2021_Bridges_affineExteriorGlue
-- name    : Noba2021.Bridges.affineExteriorGlue
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T15:30:56.346334+00:00
-- url     : https://prove2.me/theorems/4f53b536-6936-531c-8eb7-d7c831b28f5b
-- title:
--   Glue the interior integral to the affine exterior
-- statement:
--   Integrate the constant exterior densities and join the three intervals at their endpoints.
-- source:
--   Noba (2021), support for optimal double-barrier strategies.

import Mathlib
open MeasureTheory ProbabilityTheory Filter Set
set_option autoImplicit false

theorem Noba2021.Bridges.affineExteriorGlue (f d g : ℝ → ℝ) (a β : ℝ) (ha : 0 ≤ a)
    (hd : Antitone d)
    (hlo : ∀ x ≤ 0, f x = f 0+β*x)
    (hhi : ∀ x ≥ a, f x = f a+x-a)
    (hdlo : ∀ x < 0, d x = β) (hdhi : ∀ x > a, d x = 1)
    (hdint : ∀ x ∈ Ioo 0 a, d x = g x)
    (hfint : ∀ x ∈ Icc 0 a, f x-f 0 = ∫ u in (0:ℝ)..x, g u) :
    ∀ x y, x ≤ y → f y-f x = ∫ u in x..y, d u := by sorry
