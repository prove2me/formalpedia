-- Prove2me | Theorems.hex_49.hex_48.Thm_Noba2021_Bridges_affineEndpointSmoothFit
-- name    : Noba2021.Bridges.affineEndpointSmoothFit
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T15:53:12.046916+00:00
-- url     : https://prove2.me/theorems/4948c5c7-a5bc-5822-94c5-9f99cc5c20da
-- title:
--   Smooth fit at the affine upper endpoint
-- statement:
--   A continuous interior slope approaching one matches the affine exterior, so the primitive is differentiable at the barrier.
-- source:
--   Noba (2021), support for optimal double-barrier strategies.

import Theorems.hex_4f.hex_53.Thm_Noba2021_Bridges_affineExteriorGlue
import Mathlib
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology
set_option autoImplicit false

theorem Noba2021.Bridges.affineEndpointSmoothFit (f g : ℝ → ℝ) (a β : ℝ) (ha : 0 < a) (hβ : 1 ≤ β)
    (hg : AntitoneOn g (Ioo 0 a))
    (hB : ∀ x ∈ Ioo 0 a, 1 ≤ g x ∧ g x ≤ β)
    (hlo : ∀ x ≤ 0, f x = f 0+β*x)
    (hhi : ∀ x ≥ a, f x = f a+x-a)
    (hfint : ∀ x ∈ Icc 0 a, f x-f 0 = ∫ u in (0:ℝ)..x, g u)
    (hgc : ContinuousWithinAt g (Icc 0 a) a) (hga : g a = 1) :
    HasDerivAt f 1 a := by sorry
