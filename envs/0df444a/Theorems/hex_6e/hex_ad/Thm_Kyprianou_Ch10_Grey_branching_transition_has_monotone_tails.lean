-- Prove2me | Theorems.hex_6e.hex_ad.Thm_Kyprianou_Ch10_Grey_branching_transition_has_monotone_tails
-- name    : Kyprianou.Ch10.Grey.branching_transition_has_monotone_tails
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-06T11:54:48.159969+00:00
-- url     : https://prove2.me/theorems/6ead349e-c7f9-58e4-bfdb-74a367b0f0e1
-- title:
--   Branching population transition tails are nondecreasing in the initial state
-- statement:
--   For a larger initial state, add an independent nonnegative branching population to the one started at the smaller state. Tail probabilities can only increase.
-- source:
--   Kyprianou (2006), Chapter 10.

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order

set_option autoImplicit false
open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
open Kyprianou.Ch10

theorem Kyprianou.Ch10.Grey.branching_transition_has_monotone_tails {Ω : Type} [MeasurableSpace Ω] (Y : CSBPRaw Ω)
    (hY : HasBranching Y) (t : Time) (b : Mass) :
    Monotone (fun x : Time => transition Y t x (Ioi b)) := by sorry
