-- Prove2me | Theorems.hex_69.hex_9d.Thm_Noba2018_Periodic_count_path_geometry
-- name    : Noba2018.Periodic.count_path_geometry
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T18:00:33.115253+00:00
-- url     : https://prove2.me/theorems/699d8004-bed0-5819-8e77-7c10bb7fa517
-- title:
--   Observation counts describe initial segments and are locally constant
-- statement:
--   For a locally finite strictly increasing observation sequence, the nth time is at most t exactly when n is less than the count through t. The count is constant just to the right of each time.
-- source:
--   Noba, Pérez, Yamazaki and Yano (2018), support for periodic dividend strategies.

import Definitions.hex_01.hex_96.Def_Noba2018_Periodic_Model

open MeasureTheory ProbabilityTheory Filter Set AvramDividend.Classical
open scoped NNReal ENNReal Topology BigOperators _root_.Classical
noncomputable section
set_option autoImplicit false

open Noba2018.Periodic

/-- Each locally finite ordered observation path has precisely the initial
segment of indices through a time, and the count is constant just to its right.
This pathwise fact is independent of the probabilistic Poisson hypotheses. -/

theorem Noba2018.Periodic.count_path_geometry {Ω : Type*} (T : ℕ → Ω → ℝ≥0) (ω : Ω)
    (hmono : StrictMono (fun n => T n ω))
    (htop : Tendsto (fun n => T n ω) atTop atTop) :
    (∀ n t, T n ω ≤ t ↔ n < count T t ω) ∧
    (∀ t, (fun s => count T s ω) =ᶠ[𝓝[Ici t] t] (fun _ => count T t ω)) := by sorry
