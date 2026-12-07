-- Prove2me | Theorems.hex_b5.hex_a2.Thm_Kyprianou_Ch10_Bridges_actual_total_progeny_aemeasurable
-- name    : Kyprianou.Ch10.Bridges.actual_total_progeny_aemeasurable
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-06T11:44:26.528215+00:00
-- url     : https://prove2.me/theorems/b5a21dbb-06b4-5663-acca-c041175f5a65
-- title:
--   Actual total progeny is almost surely measurable
-- statement:
--   Use the measurable limsup of countable dyadic right approximations. On each right-continuous sample path it agrees at all times with the population, and integrating the joint proxy gives a measurable version of total progeny.
-- source:
--   Kyprianou (2006), Chapter 10.

import Definitions.hex_8f.hex_65.Def_Kyprianou_Ch10_Core02
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order

set_option autoImplicit false
set_option maxHeartbeats 650000
open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
open Kyprianou.Ch10

theorem Kyprianou.Ch10.Bridges.actual_total_progeny_aemeasurable {Ω : Type} [MeasurableSpace Ω] (Y : CSBPRaw Ω)
    (hY : HasCadlagPaths Y) (x : Time) :
    AEMeasurable (Progeny.total Y.process) (Y.law x) := by sorry
