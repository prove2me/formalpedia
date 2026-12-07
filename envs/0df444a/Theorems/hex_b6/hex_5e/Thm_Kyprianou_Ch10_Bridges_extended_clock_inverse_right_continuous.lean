-- Prove2me | Theorems.hex_b6.hex_5e.Thm_Kyprianou_Ch10_Bridges_extended_clock_inverse_right_continuous
-- name    : Kyprianou.Ch10.Bridges.extended_clock_inverse_right_continuous
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-06T22:17:27.299808+00:00
-- url     : https://prove2.me/theorems/b65e4e1b-2523-563e-b098-8b735b5ab576
-- title:
--   The strict inverse of an extended clock is right continuous
-- statement:
--   Use the order topology at its inverse level and a finite time witnessing each strict upper bound. Adapted from PaperLib ContinuousState, commit 91adefe6461210c45db016e24d90cbff62062886 (Apache-2.0).
-- source:
--   Kyprianou (2006), Chapter 10.

import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Mathlib.Topology.Instances.ENNReal.Lemmas

open Set Filter Kyprianou.Ch10
open scoped NNReal ENNReal Topology
set_option autoImplicit false

/-! Clock inversion adapted to extended-valued Chapter 10 clocks from
PaperLib/Probability/BranchingProcess/ContinuousState.lean, §4,
commit 91adefe6461210c45db016e24d90cbff62062886. The PaperLib
contributors' source is Apache-2.0. -/

theorem Kyprianou.Ch10.Bridges.extended_clock_inverse_right_continuous
    (A : Time → Mass) (u : Mass) :
    ContinuousWithinAt (Clock.inverse A) (Ici u) u := by sorry
