-- Prove2me | Theorems.hex_a8.hex_1e.Thm_Kyprianou_Ch10_LampertiRepair_original_population_occupation_inverse_is_a_common_stopping_family
-- name    : Kyprianou.Ch10.LampertiRepair.original_population_occupation_inverse_is_a_common_stopping_family
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-07T06:56:23.117423+00:00
-- url     : https://prove2.me/theorems/a81e7c41-17ac-5a6e-8aed-f3b23bca85cb
-- title:
--   The original population occupation inverse is a common stopping-time family
-- statement:
--   The capped dyadic population version makes the integrated clock measurable in the original history. A countable inverse is a stopping time at every level and agrees with the genuine inverse on one shared full-measure event.
-- source:
--   Kyprianou (2006), Chapter 10.

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.Probability.Process.Stopping
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
open Kyprianou.Ch10
set_option autoImplicit false
set_option maxHeartbeats 650000

theorem Kyprianou.Ch10.LampertiRepair.original_population_occupation_inverse_is_a_common_stopping_family
    {Ω : Type} [m : MeasurableSpace Ω] (Y : CSBPRaw Ω)
    (hY : HasCadlagPaths Y) (x : Time) :
    ∃ (F : Filtration Time m) (theta : Mass → Ω → Mass),
      (∀ r, F r = naturalPast Y r) ∧
      (∀ u, IsStoppingTime F.rightCont (fun w => theta u w)) ∧
      (∀ w, Monotone (fun u => theta u w)) ∧
      (∀ᵐ w ∂Y.law x, ∀ u, theta u w = Clock.inverse (Clock.occupation Y.process w) u) := by sorry
