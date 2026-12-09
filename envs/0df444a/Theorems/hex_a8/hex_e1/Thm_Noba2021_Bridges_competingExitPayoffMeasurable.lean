-- Prove2me | Theorems.hex_a8.hex_e1.Thm_Noba2021_Bridges_competingExitPayoffMeasurable
-- name    : Noba2021.Bridges.competingExitPayoffMeasurable
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T14:03:32.39279+00:00
-- url     : https://prove2.me/theorems/a8e1959e-9d1d-5e17-9eb5-57377ae6f49c
-- title:
--   Measurable discounted competing exit payoffs
-- statement:
--   Measurable strict exit times yield measurable discounted upper and lower payoffs.
-- source:
--   Noba (2021), On the optimality of double barrier strategies for Lévy processes: https://arxiv.org/abs/1908.05906.

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Theorems.hex_51.hex_72.Thm_Noba2021_Bridges_strictPositivePassageMeasurable
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Noba2021
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem Noba2021.Bridges.competingExitPayoffMeasurable {Ω : Type} [MeasurableSpace Ω]
    (Y : ℝ≥0 → Ω → ℝ) (l u q : ℝ)
    (hY : ∀ t, Measurable (Y t))
    (hc : ∀ ω t, ContinuousWithinAt (fun s => Y s ω) (Ici t) t) :
    (Measurable (fun ω => if firstAbove Y u ω < firstBelow Y l ω
      then disc q (firstAbove Y u ω) else 0)) ∧
    (Measurable (fun ω => if firstBelow Y l ω < firstAbove Y u ω
      then disc q (firstBelow Y l ω) else 0)) := by sorry
