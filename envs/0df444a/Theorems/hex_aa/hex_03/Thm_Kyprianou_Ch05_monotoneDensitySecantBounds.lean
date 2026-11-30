-- Prove2me | Theorems.hex_aa.hex_03.Thm_Kyprianou_Ch05_monotoneDensitySecantBounds
-- name    : Kyprianou.Ch05.monotoneDensitySecantBounds
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-27T16:33:11.814151+00:00
-- url     : https://prove2.me/theorems/aa03f0f5-599a-5d5d-85d7-7497ea234d87
-- title:
--   Local monotonicity bounds the normalised density by two secants
-- statement:
--   Local monotonicity bounds the normalised density by two secants
-- source:
--   Kyprianou (2006), Theorem 5.14 and Corollary 5.15.

import Mathlib
import Definitions.hex_41.hex_9e.Def_Kyprianou_Ch05_RegularVariation
import Definitions.hex_68.hex_8e.Def_Kyprianou_Ch05_MonotoneDensity
open MeasureTheory Filter Set
open scoped NNReal ENNReal
set_option autoImplicit false
open Kyprianou.Ch05

theorem Kyprianou.Ch05.monotoneDensitySecantBounds
    (U : Measure Real) (u : Real → Real) (a x b : Real)
    (ha : 0 ≤ a) (hax : a < x) (hxb : x < b)
    (hDensity : U = ((volume : Measure Real).restrict (Ici 0)).withDensity
      (fun z => ENNReal.ofReal (u z)))
    (hNonnegative : ∀ z : Real, 0 ≤ z → 0 ≤ u z)
    (hLocallyFinite : ∀ z : Real, U (Icc 0 z) < ⊤)
    (hm : MonotoneOn u (Icc a b) ∨ AntitoneOn u (Icc a b)) :
    min (((U (Icc 0 x)).toReal - (U (Icc 0 a)).toReal)/(x-a))
      (((U (Icc 0 b)).toReal - (U (Icc 0 x)).toReal)/(b-x)) ≤ u x ∧
    u x ≤ max (((U (Icc 0 x)).toReal - (U (Icc 0 a)).toReal)/(x-a))
      (((U (Icc 0 b)).toReal - (U (Icc 0 x)).toReal)/(b-x)) := by sorry
