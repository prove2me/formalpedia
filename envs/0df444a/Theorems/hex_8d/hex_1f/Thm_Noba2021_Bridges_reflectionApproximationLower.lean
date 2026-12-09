-- Prove2me | Theorems.hex_8d.hex_1f.Thm_Noba2021_Bridges_reflectionApproximationLower
-- name    : Noba2021.Bridges.reflectionApproximationLower
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T14:29:22.700949+00:00
-- url     : https://prove2.me/theorems/8d1f330b-04a4-57e1-9fde-76d39ac8131b
-- title:
--   Càdlàg reflection controlled by outer grid approximations
-- statement:
--   Approximate the running-supremum iterations from right-hand grid observations and apply a pointwise lower-limit bound.
-- source:
--   Noba (2021), On the optimality of double barrier strategies for Lévy processes: https://arxiv.org/abs/1908.05906.

import Definitions.hex_8f.hex_ef.Def_Kyprianou_Ch08_StorageSkorokhodCore
import Mathlib
open MeasureTheory Set Filter
open Kyprianou.Ch08.StorageV2.DeterministicConstruction
open scoped ENNReal Topology
set_option autoImplicit false

theorem Noba2021.Bridges.reflectionApproximationLower (y : ℝ → ℝ) (a T : ℝ)
    (as bs ys : ℕ → ℝ → ℝ)
    (hn : ∀ k t, 0 ≤ as k t ∧ 0 ≤ bs k t)
    (hy : ∀ t ≤ T, Tendsto (fun k => ys k t) atTop (𝓝 (y t)))
    (ha : ∀ k (s t : ℝ), s ≤ t → t ≤ T → ys k s + bs k s - a ≤ as k t)
    (hb : ∀ k (s t : ℝ), s ≤ t → t ≤ T → as k s - ys k s ≤ bs k t) :
    ENNReal.ofReal (Lst y a T) ≤ liminf (fun k => ENNReal.ofReal (as k T)) atTop ∧
      ENNReal.ofReal (Rst y a T) ≤ liminf (fun k => ENNReal.ofReal (bs k T)) atTop := by sorry
