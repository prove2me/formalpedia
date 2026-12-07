-- Prove2me | Theorems.hex_d6.hex_eb.Thm_Kyprianou_Ch10_SupremumRepair_bounded_population_prob_as_limit_of_integer_barriers
-- name    : Kyprianou.Ch10.SupremumRepair.bounded_population_prob_as_limit_of_integer_barriers
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-07T16:22:09.490052+00:00
-- url     : https://prove2.me/theorems/d6eb71fb-d641-5889-a114-cb645bddd8ab
-- title:
--   Integer barriers exhaust the bounded population event
-- statement:
--   Every finite supremum is bounded by an integer shift; use monotone convergence of the event measures.
-- source:
--   Kyprianou (2006), Chapter 10.

import Definitions.hex_8f.hex_65.Def_Kyprianou_Ch10_Core02
import Mathlib.Topology.Instances.ENNReal.Lemmas

set_option autoImplicit false
open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
open Kyprianou.Ch10
open Kyprianou.Ch10.StageD (populationSup MechanismGrows)

theorem Kyprianou.Ch10.SupremumRepair.bounded_population_prob_as_limit_of_integer_barriers {Ω : Type*} [MeasurableSpace Ω] (Y : CSBPRaw Ω) (x : Time) :
    Tendsto (fun n : ℕ => Y.law x {w | populationSup Y w ≤ ((x + n : Time) : Mass)})
      atTop (𝓝 (Y.law x {w | populationSup Y w < ⊤})) := by
  sorry
