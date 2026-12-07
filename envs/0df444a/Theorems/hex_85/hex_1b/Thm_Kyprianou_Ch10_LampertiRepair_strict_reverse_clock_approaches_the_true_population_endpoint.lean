-- Prove2me | Theorems.hex_85.hex_1b.Thm_Kyprianou_Ch10_LampertiRepair_strict_reverse_clock_approaches_the_true_population_endpoint
-- name    : Kyprianou.Ch10.LampertiRepair.strict_reverse_clock_approaches_the_true_population_endpoint
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-07T08:51:19.735732+00:00
-- url     : https://prove2.me/theorems/851b300b-4b30-582d-a97a-a40c4c9b79e8
-- title:
--   The strict reverse occupation inverse approaches the true population endpoint
-- statement:
--   Strict level witnesses bound the inverse below a finite endpoint. Monotonicity and strict occupation increase force convergence from below, or divergence at an infinite physical endpoint.
-- source:
--   Kyprianou (2006), Chapter 10.

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Mathlib.Topology.Order.LeftRightNhds

open MeasureTheory Set Filter Kyprianou.Ch10
open scoped ENNReal NNReal Topology
set_option autoImplicit false

theorem Kyprianou.Ch10.LampertiRepair.strict_reverse_clock_approaches_the_true_population_endpoint (A : Time → Mass) (hA : Monotone A) (L e : Mass)
    (hStrict : ∀ t : Time, (t : Mass) < e → A t < L)
    (hReach : ∀ u < L, ∃ t : Time, (t : Mass) < e ∧ u < A t) :
    (e = ⊤ → Tendsto (fun u => (Clock.inverse A u).toNNReal) (𝓝[<] L) atTop) ∧
    (e ≠ ⊤ → Tendsto (fun u => (Clock.inverse A u).toNNReal)
      (𝓝[<] L) (𝓝[<] e.toNNReal)) := by sorry
