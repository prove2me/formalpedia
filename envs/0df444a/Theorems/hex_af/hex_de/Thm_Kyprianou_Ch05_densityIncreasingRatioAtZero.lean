-- Prove2me | Theorems.hex_af.hex_de.Thm_Kyprianou_Ch05_densityIncreasingRatioAtZero
-- name    : Kyprianou.Ch05.densityIncreasingRatioAtZero
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-27T20:27:27.881939+00:00
-- url     : https://prove2.me/theorems/afde05cc-407b-4f55-825a-7c87ad20488a
-- title:
--   Increasing density ratio bound at zero
-- statement:
--   Increasing density ratio bound at zero
-- source:
--   Kyprianou (2006), Theorems 5.13–5.15, Abelian implications.

import Mathlib
import Definitions.hex_41.hex_9e.Def_Kyprianou_Ch05_RegularVariation
open MeasureTheory Filter Set
open scoped NNReal ENNReal
open Kyprianou.Ch05
set_option autoImplicit false

theorem Kyprianou.Ch05.densityIncreasingRatioAtZero
    (u : Real → Real) (delta x y : Real)
    (hx : 0 < x) (hxd : x ≤ delta) (hy : 0 < y) (hy1 : y ≤ 1)
    (hm : MonotoneOn u (Ioc 0 delta)) (hu : 0 < u x) :
    u (x*y)/u x ≤ 1 := by sorry
