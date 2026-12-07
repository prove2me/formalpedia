-- Prove2me | Theorems.hex_53.hex_fd.Thm_Kyprianou_Ch10_Grey_actual_population_transition_kernel
-- name    : Kyprianou.Ch10.Grey.actual_population_transition_kernel
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-06T11:57:11.689508+00:00
-- url     : https://prove2.me/theorems/53fdc65f-4e91-5047-95c0-875334089afc
-- title:
--   The actual branching transitions form a measurable kernel
-- statement:
--   Monotone upper tails give measurable dependence on the initial state. A generating pi-system promotes this to measurability for every Borel event, including the absorbing infinity state.
-- source:
--   Kyprianou (2006), Chapter 10.

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Mathlib.MeasureTheory.Measure.GiryMonad
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order

set_option autoImplicit false
open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
open Kyprianou.Ch10

theorem Kyprianou.Ch10.Grey.actual_population_transition_kernel {Ω : Type} [MeasurableSpace Ω] (Y : CSBPRaw Ω)
    (hY : HasBranching Y) (t : Time) :
    Measurable (extendedTransition Y t) := by sorry
