-- Prove2me | Theorems.hex_c9.hex_d1.Thm_Kyprianou_Ch10_Bridges_stopped_population_density_as_reverse_height
-- name    : Kyprianou.Ch10.Bridges.stopped_population_density_as_reverse_height
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-06T21:43:30.518111+00:00
-- url     : https://prove2.me/theorems/c9d1763d-2ab8-5ae6-8238-fce797ded0c9
-- title:
--   The stopped population density equals the normalized reverse height
-- statement:
--   The reverse signal is the finite stopped population, with both infinite cases contributing zero weight.
-- source:
--   Kyprianou (2006), Chapter 10.

import Definitions.hex_58.hex_e9.Def_Kyprianou_Ch10_Core03

open MeasureTheory Set Filter
open scoped NNReal ENNReal
open Kyprianou.Ch10
open Kyprianou.Ch10.StageDConditioning (populationDensity)
set_option autoImplicit false

theorem Kyprianou.Ch10.Bridges.stopped_population_density_as_reverse_height
    {Ω : Type*} [MeasurableSpace Ω] (Y : CSBPRaw Ω) (x t : Time) (w : Ω) :
    let φ := Clock.inverse (Clock.occupation Y.process w) (t : Mass)
    (if φ = ⊤ then 0 else populationDensity Y 0 x φ.toNNReal w) =
      (match lampertiReverse Y w t with
       | none => 0
       | some z => ENNReal.ofReal (z / (x : ℝ))) := by sorry
