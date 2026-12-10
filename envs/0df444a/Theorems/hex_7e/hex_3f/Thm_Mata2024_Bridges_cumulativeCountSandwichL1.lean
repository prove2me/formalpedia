-- Prove2me | Theorems.hex_7e.hex_3f.Thm_Mata2024_Bridges_cumulativeCountSandwichL1
-- name    : Mata2024.Bridges.cumulativeCountSandwichL1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-10T17:32:45.531189+00:00
-- url     : https://prove2.me/theorems/7e3f66ae-fdff-516d-b2f2-75a6c84c7595
-- title:
--   cumulativeCountSandwichL1
-- statement:
--   The paired real cumulative-count inequalities imply convergence of the normalized regulator gap in L¹.
-- source:
--   Mata López et al. (2024), support for regime-switching dividend strategies.

import Mathlib
open MeasureTheory Set Filter
open scoped Topology
set_option autoImplicit false

theorem Mata2024.Bridges.cumulativeCountSandwichL1 {A : Type} [MeasurableSpace A] (μ : Measure A)
    (U V : A → ℝ) (hU : Integrable U μ) (hV : Integrable V μ)
    (X Y L R : ℝ → A → ℝ)
    (hX : ∀ ε > 0, Integrable (X ε) μ)
    (hY : ∀ ε > 0, Integrable (Y ε) μ)
    (hL : ∀ ε > 0, AEStronglyMeasurable (L ε) μ)
    (hR : ∀ ε > 0, AEStronglyMeasurable (R ε) μ)
    (hB : ∀ ε > 0, ∀ᵐ a ∂μ, X ε a ≤ L ε a ∧ L ε a ≤ U a ∧
        Y ε a ≤ R ε a ∧ R ε a ≤ V a)
    (hUX : Tendsto (fun ε : ℝ => ∫ a,X ε a ∂μ) (𝓝[>] 0) (𝓝 (∫ a,U a ∂μ)))
    (hVY : Tendsto (fun ε : ℝ => ∫ a,Y ε a ∂μ) (𝓝[>] 0) (𝓝 (∫ a,V a ∂μ))) :
    Tendsto (fun ε : ℝ => ∫ a, |(L ε a-R ε a)-(U a-V a)| ∂μ) (𝓝[>] 0) (𝓝 0) := by sorry
