-- Prove2me | Theorems.hex_72.hex_7c.Thm_Kyprianou_Ch10_LampertiRepair_extended_exponential_law_determined_by_strict_tails
-- name    : Kyprianou.Ch10.LampertiRepair.extended_exponential_law_determined_by_strict_tails
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-07T12:30:55.409279+00:00
-- url     : https://prove2.me/theorems/727c55d8-27c5-506d-82ee-e65e78f9cdf5
-- title:
--   Extended exponential killing laws are determined by their finite strict tails
-- statement:
--   Complementary interval probabilities determine the probability law, including a possible infinite lifetime.
-- source:
--   Kyprianou (2006), Chapter 10.

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order

open MeasureTheory Set Kyprianou.Ch10
open scoped NNReal ENNReal
set_option autoImplicit false

theorem Kyprianou.Ch10.LampertiRepair.extended_exponential_law_determined_by_strict_tails (P Q : Measure Mass) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (q : Time) (hP : Killing.HasExponentialKilling P id q)
    (hQ : Killing.HasExponentialKilling Q id q) : P = Q := by sorry
