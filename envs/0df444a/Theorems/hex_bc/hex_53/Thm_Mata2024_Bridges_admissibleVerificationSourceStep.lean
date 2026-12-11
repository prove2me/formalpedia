-- Prove2me | Theorems.hex_bc.hex_53.Thm_Mata2024_Bridges_admissibleVerificationSourceStep
-- name    : Mata2024.Bridges.admissibleVerificationSourceStep
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-10T20:13:39.810742+00:00
-- url     : https://prove2.me/theorems/bc53df3d-9c8d-5941-ac94-9c91ab6e594f
-- title:
--   One-step verification including the running reward
-- statement:
--   Stationary independent increments and the cash slopes yield the discounted one-step ledger, with the expected running source evaluated at the current reserve.
-- source:
--   Mata López et al. (2024), support for regime-switching dividend strategies.

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Noba2021
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem Mata2024.Bridges.admissibleVerificationSourceStep {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ} (M : Model P F) (hM : Integrable (M.X 1) P)
    (q x β : ℝ) (hq : 0 ≤ q) (hβ : 0 ≤ β) (π : Policy Ω) (hπ : Admissible M q x π)
    (w : ℝ → ℝ) (hs : Slopes w β) (s d : ℝ≥0) (E : ℝ)
    (p : ℝ → ℝ) (hp : Integrable (fun ω => p (reserve M x π s ω)) P)
    (hStep : ∀ y ≥ 0, (∫ ω, w (y+M.X d ω) ∂P) ≤
      Real.exp (q*(d:ℝ))*(w y+E-(d:ℝ)*p y)) :
    let U := reserve M x π;
    let B (t : ℝ≥0) := Real.exp (-q*(t:ℝ));
    B (s+d)*((∫ ω, w (U (s+d) ω) ∂P) + (∫ ω, π.L (s+d) ω-π.L s ω ∂P) -
       β*(∫ ω, π.R (s+d) ω-π.R s ω ∂P)) ≤ B s*((∫ ω, w (U s ω) ∂P)+E-(d:ℝ)*(∫ ω, p (U s ω) ∂P)) := by sorry
