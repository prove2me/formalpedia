-- Prove2me | Theorems.hex_c5.hex_02.Thm_Kyprianou_Ch05_cumulativeRatioEnvelopeInfinity
-- name    : Kyprianou.Ch05.cumulativeRatioEnvelopeInfinity
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-27T20:21:03.492616+00:00
-- url     : https://prove2.me/theorems/c5028656-04e8-5ab0-8a7c-2974abdd766b
-- title:
--   Eventually the cumulative ratios are bounded by a polynomial
-- statement:
--   Eventually the cumulative ratios are bounded by a polynomial
-- source:
--   Kyprianou (2006), Theorem 5.13, Abelian direction.

import Mathlib
import Definitions.hex_41.hex_9e.Def_Kyprianou_Ch05_RegularVariation
open MeasureTheory Filter Set
open scoped NNReal ENNReal
set_option autoImplicit false
open Kyprianou.Ch05

theorem Kyprianou.Ch05.cumulativeRatioEnvelopeInfinity
    (F : Real → Real) (rho p : Real) (hrho : 0 ≤ rho) (hp : rho < p)
    (hm : Monotone F) (hn : ∀ x : Real, 0 ≤ F x)
    (hpos : ∀ᶠ x in atTop, 0 < F x)
    (hDouble : Tendsto (fun x => F (2*x)/F x) atTop (nhds ((2:Real)^rho))) :
    ∀ᶠ x : Real in atTop, ∀ y : Real, 0 < y →
      ‖Real.exp (-y)*(F (x*y)/F x)‖ ≤ Real.exp (-y)*(1+(2*y)^p) := by sorry
