-- Prove2me | Theorems.hex_51.hex_72.Thm_Noba2021_Bridges_strictPositivePassageMeasurable
-- name    : Noba2021.Bridges.strictPositivePassageMeasurable
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T13:57:53.073689+00:00
-- url     : https://prove2.me/theorems/51723aef-fb05-5a1d-af4e-54d11e0fb47c
-- title:
--   Measurable strict first-passage times
-- statement:
--   For right-continuous paths, countably many positive rational observations determine the strict first-passage time.
-- source:
--   Noba (2021), On the optimality of double barrier strategies for Lévy processes: https://arxiv.org/abs/1908.05906.

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Mathlib
open MeasureTheory ProbabilityTheory Filter Set Noba2021
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem Noba2021.Bridges.strictPositivePassageMeasurable {Ω : Type} [MeasurableSpace Ω] (U : ℝ≥0 → Ω → ℝ) (a : ℝ)
    (hU : ∀ t, Measurable (U t))
    (hR : ∀ ω t, ContinuousWithinAt (fun s => U s ω) (Ici t) t) :
    @Measurable Ω ℝ≥0∞ _ _ (fun ω => firstAbove U a ω) := by sorry
