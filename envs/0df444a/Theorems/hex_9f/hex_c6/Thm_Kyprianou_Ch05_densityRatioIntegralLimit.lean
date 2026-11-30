-- Prove2me | Theorems.hex_9f.hex_c6.Thm_Kyprianou_Ch05_densityRatioIntegralLimit
-- name    : Kyprianou.Ch05.densityRatioIntegralLimit
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-27T18:44:00.632362+00:00
-- url     : https://prove2.me/theorems/9fc6fab5-574f-4540-ac05-730a80541a5d
-- title:
--   Dominated convergence for normalised density integrals
-- statement:
--   Dominated convergence for normalised density integrals
-- source:
--   Kyprianou (2006), Theorems 5.13–5.14, Abelian direction.

import Mathlib
open MeasureTheory Filter Set
open scoped NNReal ENNReal
set_option autoImplicit false

theorem Kyprianou.Ch05.densityRatioIntegralLimit
    (u : Real → Real) (rho : Real) (l : Filter Real) [l.IsCountablyGenerated]
    (hu : Measurable u) (hrho : 0 < rho)
    (hRatio : ∀ y : Real, 0 < y → y ≤ 1 →
      Tendsto (fun x => u (x*y)/u x) l (nhds (y^(rho-1))))
    (B : Real → Real) (hB : IntegrableOn B (Ioc 0 1))
    (hBound : ∀ᶠ x in l, ∀ᵐ y ∂volume.restrict (Ioc 0 1),
      ‖u (x*y)/u x‖ ≤ B y) :
    Tendsto (fun x => ∫ y in Ioc (0 : Real) 1,
      u (x*y)/u x) l (nhds (1/rho)) := by sorry
