-- Prove2me | Theorems.hex_95.hex_2f.Thm_Kyprianou_Ch05_densityReciprocalDyadicBound
-- name    : Kyprianou.Ch05.densityReciprocalDyadicBound
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-27T20:27:09.924001+00:00
-- url     : https://prove2.me/theorems/952ff873-c3fd-4467-b2a2-8985b1b10da1
-- title:
--   Reciprocal dyadic domination at zero
-- statement:
--   Reciprocal dyadic domination at zero
-- source:
--   Kyprianou (2006), Theorems 5.13–5.15, Abelian implications.

import Mathlib
import Definitions.hex_41.hex_9e.Def_Kyprianou_Ch05_RegularVariation
open MeasureTheory Filter Set
open scoped NNReal ENNReal
open Kyprianou.Ch05
set_option autoImplicit false

theorem Kyprianou.Ch05.densityReciprocalDyadicBound
    (u : Real → Real) (delta q x y : Real)
    (hd : 0 < delta) (hq : 0 ≤ q) (hx : 0 < x)
    (hxd : x ≤ delta) (hy : 0 < y) (hy1 : y ≤ 1)
    (hn : ∀ z : Real, 0 < z → 0 ≤ u z)
    (hm : AntitoneOn u (Ioc 0 delta))
    (hhalf : ∀ z : Real, 0 < z → z ≤ delta →
      u (z/2) ≤ (2:Real)^q * u z) :
    u (x*y) ≤ (2/y)^q * u x := by sorry
