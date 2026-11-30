-- Prove2me | Theorems.hex_5c.hex_24.Thm_Kyprianou_Ch05_stablePassagePowerScalingV1
-- name    : Kyprianou.Ch05.stablePassagePowerScalingV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-27T16:00:00.359678+00:00
-- url     : https://prove2.me/theorems/5c246e91-12b7-428f-b0d0-a8b7ddeaee96
-- title:
--   Stable passage density power scaling
-- statement:
--   Stable passage density power scaling
-- source:
--   Kyprianou (2006), Chapter 5

import Mathlib
open MeasureTheory Set Filter
open scoped NNReal ENNReal
set_option autoImplicit false

theorem Kyprianou.Ch05.stablePassagePowerScalingV1 (alpha x u y : Real) (hx : 0 < x) (hu : 0 < u)
    (hy : 0 < y) (hy1 : y < 1) :
    x ^ (2 : Nat) * ((x-x*y) ^ (alpha-1) * (x*y+x*u) ^ (-1-alpha)) =
      (1-y) ^ (alpha-1) * (y+u) ^ (-1-alpha) := by sorry
