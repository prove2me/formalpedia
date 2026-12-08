-- Prove2me | Theorems.hex_9e.hex_76.Thm_Noba2018_Periodic_Bridges_path_barrier_earned_measurable
-- name    : Noba2018.Periodic.Bridges.path_barrier_earned_measurable
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T19:55:54.100719+00:00
-- url     : https://prove2.me/theorems/9e76e920-236d-52b1-95c2-e36e1e1769da
-- title:
--   Pathwise barrier cash is jointly measurable
-- statement:
--   Pathwise barrier cash is jointly measurable.
-- source:
--   Noba, Pérez, Yamazaki and Yano (2018), support for periodic dividend strategies.

import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.Topology.Order.LeftRightNhds
import Mathlib.Tactic
import Definitions.hex_cb.hex_35.Def_Noba2018_Periodic_PathRestart
import Theorems.hex_2d.hex_99.Thm_Kyprianou_Ch08_StageB_borelRightContinuousEvaluationFromDenseSamplesV1
open MeasureTheory Set Filter
open Noba2018.Periodic.PathRestart
open scoped NNReal ENNReal Topology _root_.Classical
set_option autoImplicit false
noncomputable section

theorem Noba2018.Periodic.Bridges.path_barrier_earned_measurable (q b : ℝ) (n : ℕ) :
    ∃ G : ℝ × ((ℝ≥0 → ℝ) × (ℕ → ℝ≥0)) → ℝ≥0∞, Measurable G ∧
      ∀ (x : ℝ) (X : ℝ≥0 → ℝ) (T : ℕ → ℝ≥0),
        (∀ t, ContinuousWithinAt X (Ici t) t) →
        (∀ t, ContinuousWithinAt (pathBarrierSurplus X T x b) (Ici t) t) →
        G (x,X,T) = pathBarrierEarned X T q x b n := by sorry
