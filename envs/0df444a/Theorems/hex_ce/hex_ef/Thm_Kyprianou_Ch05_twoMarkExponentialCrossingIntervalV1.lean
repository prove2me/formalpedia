-- Prove2me | Theorems.hex_ce.hex_ef.Thm_Kyprianou_Ch05_twoMarkExponentialCrossingIntervalV1
-- name    : Kyprianou.Ch05.twoMarkExponentialCrossingIntervalV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-27T18:51:50.015372+00:00
-- url     : https://prove2.me/theorems/ceef76ee-82a9-4aca-be1a-ab70333be721
-- title:
--   Two-mark exponential integral over the crossing interval
-- statement:
--   Two-mark exponential integral over the crossing interval
-- source:
--   Kyprianou (2006), Exercise 5.7

import Mathlib
open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology Classical
set_option autoImplicit false

theorem Kyprianou.Ch05.twoMarkExponentialCrossingIntervalV1 (q beta gamma v z : Real) (hgq : gamma < q) (hv : 0 ≤ v) (hz : 0 < z) :
    (∫⁻ x in Ioi (0 : Real), if 0 ≤ v ∧ v ≤ x ∧ x < v+z then
      ENNReal.ofReal (Real.exp (-q*x-beta*v-gamma*(v+z-x))) else 0) =
      ENNReal.ofReal (Real.exp (-(q+beta)*v)) *
        ENNReal.ofReal ((Real.exp (-gamma*z)-Real.exp (-q*z))/(q-gamma)) := by sorry
