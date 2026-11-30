-- Prove2me | Theorems.hex_5f.hex_d4.Thm_Kyprianou_Ch05_exponentialDeficitScalingUpperV1
-- name    : Kyprianou.Ch05.exponentialDeficitScalingUpperV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-27T19:02:52.275811+00:00
-- url     : https://prove2.me/theorems/5fd449ee-44a7-4d60-b953-c071d0b9ab96
-- title:
--   The positive exponential deficit has at most linear scaling
-- statement:
--   The positive exponential deficit has at most linear scaling
-- source:
--   Kyprianou (2006), Exercise 5.7

import Mathlib
import Definitions.hex_54.hex_7a.Def_Kyprianou_Ch05_KilledSubordinatorPotential
open MeasureTheory Filter Set
open scoped ENNReal NNReal Topology
set_option autoImplicit false
open Kyprianou.Ch05

theorem Kyprianou.Ch05.exponentialDeficitScalingUpperV1 (a y : Real) (ha : 1 ≤ a) :
    1-Real.exp (-a*y) ≤ a*(1-Real.exp (-y)) := by sorry
