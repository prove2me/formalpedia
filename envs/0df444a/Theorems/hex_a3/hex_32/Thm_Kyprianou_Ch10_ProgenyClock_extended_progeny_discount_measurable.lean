-- Prove2me | Theorems.hex_a3.hex_32.Thm_Kyprianou_Ch10_ProgenyClock_extended_progeny_discount_measurable
-- name    : Kyprianou.Ch10.ProgenyClock.extended_progeny_discount_measurable
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-07T15:50:49.757238+00:00
-- url     : https://prove2.me/theorems/a3329d0b-5d1d-5928-b6c9-7c10b0c8c488
-- title:
--   The extended progeny discount is measurable
-- statement:
--   Split finite and infinite times at zero and positive rates, using the Borel exponential on finite times.
-- source:
--   Kyprianou (2006), Chapter 10.

import Definitions.hex_8f.hex_65.Def_Kyprianou_Ch10_Core02
import Mathlib.Topology.Instances.ENNReal.Lemmas

open MeasureTheory Set
open scoped NNReal ENNReal
open Kyprianou.Ch10
open Kyprianou.Ch10.StageD (extendedProgenyLaplace)
set_option autoImplicit false

theorem Kyprianou.Ch10.ProgenyClock.extended_progeny_discount_measurable (q : Time) :
    Measurable (extendedProgenyLaplace q) := by
  sorry
