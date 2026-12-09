-- Prove2me | Theorems.hex_d6.hex_89.Thm_Noba2021_Bridges_localDensityIncrementBound
-- name    : Noba2021.Bridges.localDensityIncrementBound
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T13:19:18.796323+00:00
-- url     : https://prove2.me/theorems/d6894966-4751-5f4c-b172-55f3c5294744
-- title:
--   Local Lipschitz bound from the benchmark density
-- statement:
--   Local bounds on a density bound function increments by that constant times the interval length.
-- source:
--   Noba (2021), On the optimality of double barrier strategies for Lévy processes: https://arxiv.org/abs/1908.05906.

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Mathlib.Tactic
open MeasureTheory Set Noba2021
open scoped Interval
set_option autoImplicit false

theorem Noba2021.Bridges.localDensityIncrementBound (f d : ℝ → ℝ) (h : DensityOn f d (Ioi 0)) (x : ℝ) (hx : 0 < x) :
    ∃ r C : ℝ, 0 < r ∧ 0 ≤ C ∧
      ∀ u v : ℝ, u ∈ Ioo (x-r) (x+r) → v ∈ Ioo (x-r) (x+r) →
        |f v-f u| ≤ C * |v-u| := by sorry
