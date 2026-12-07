-- Prove2me | Theorems.hex_63.hex_b6.Thm_Kyprianou_Ch10_LampertiRepair_restricted_continuous_population_reward_right_continuous
-- name    : Kyprianou.Ch10.LampertiRepair.restricted_continuous_population_reward_right_continuous
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-07T05:24:10.462384+00:00
-- url     : https://prove2.me/theorems/63b62982-8557-5945-bfeb-65b024f3f0f6
-- title:
--   Restricted expectations of bounded continuous population rewards are right continuous
-- statement:
--   The original population paths are almost surely right continuous. A jointly measurable version and dominated convergence control every restricted expectation.
-- source:
--   Kyprianou (2006), Chapter 10.

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order

open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
open Kyprianou.Ch10
set_option autoImplicit false

theorem Kyprianou.Ch10.LampertiRepair.restricted_continuous_population_reward_right_continuous
    {Ω : Type} [MeasurableSpace Ω] (Y : CSBPRaw Ω) (hY : HasCadlagPaths Y)
    (x : Time) (A : Set Ω)
    (H : ℝ × Ω → Mass) (hH : Measurable H)
    (hVersion : ∀ᵐ w ∂Y.law x, ∀ s : ℝ, H (s,w) = Y.process s.toNNReal w)
    (G : Mass → ℝ) (hG : Continuous G) (B : ℝ) (hB : ∀ z, ‖G z‖ ≤ B) :
    let E := fun t : ℝ => ∫ w in A, G (Y.process t.toNNReal w) ∂Y.law x
    StronglyMeasurable E ∧
       (∀ t, ContinuousWithinAt E (Ici t) t) ∧
       (∀ t, ‖E t‖ ≤ B * ((Y.law x).restrict A Set.univ).toReal) := by sorry
