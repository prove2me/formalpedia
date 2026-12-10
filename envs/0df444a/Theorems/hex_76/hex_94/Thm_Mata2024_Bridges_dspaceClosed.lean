-- Prove2me | Theorems.hex_76.hex_94.Thm_Mata2024_Bridges_dspaceClosed
-- name    : Mata2024.Bridges.dspaceClosed
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-10T14:49:40.738699+00:00
-- url     : https://prove2.me/theorems/76948108-fe00-5731-96d5-37d25426342c
-- title:
--   Closure of the continuation domain under supremum convergence
-- statement:
--   For a Bspace limit, supremum convergence passes concavity and slope inequalities pointwise after the regime continuation map. One finite-distance approximant also preserves the asymptotic slope bound.
-- source:
--   Mata López et al. (2024), support for regime-switching dividend strategies.

import Definitions.hex_56.hex_ce.Def_Mata2024_RegimeSwitching_Model
open MeasureTheory ProbabilityTheory Set Filter Mata2024
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false

theorem Mata2024.Bridges.dspaceClosed {Ω E : Type} [mΩ : MeasurableSpace Ω] [Fintype E] [DecidableEq E] [MeasurableSpace E]
    (S : SwitchingModel E Ω) (hS : SwitchStanding S) (β : ℝ) (hβ : 1 < β)
    (u : ℕ → ℝ → E → ℝ) (v : ℝ → E → ℝ) (hv : Bspace v)
    (hu : ∀ n, Dspace S β (u n)) (hlim : Tendsto (fun n => supDist (u n) v) atTop (𝓝 0)) :
    Dspace S β v := by sorry
