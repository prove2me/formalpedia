-- Prove2me | Theorems.hex_a4.hex_4b.Thm_Mata2024_Bridges_modelStartingGapExitSandwich
-- name    : Mata2024.Bridges.modelStartingGapExitSandwich
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-10T20:46:19.774097+00:00
-- url     : https://prove2.me/theorems/a44b223e-b3f1-5cfd-95a4-1356427a66c4
-- title:
--   ModelStartingGapExitSandwich
-- statement:
--   The two actual reflected reserves are separated by the initial perturbation before the earlier exit and coincide after the later exit.
-- source:
--   Mata López et al. (2024), support for regime-switching dividend strategies.

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Noba2021
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem Mata2024.Bridges.modelStartingGapExitSandwich {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ} (M : Model P F)
    (a x e : ℝ) (ha : 0 < a) (hx : 0 ≤ x) (he : 0 ≤ e)
    (hxe : x+e ≤ a) :
    let π := barrier M a x
    let ρ := barrier M a (x+e)
    let W (b : ℝ) (t : ℝ≥0) (ω : Ω) := b+M.X t ω
    let U (b : ℝ) := firstAbove (W b) a
    let D (b : ℝ) := firstBelow (W b) 0
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0,
      (∀ s : ℝ≥0, (s:WithTop ℝ≥0) < min (U (x+e) ω) (D x ω) →
        reserve M x π s ω=x+M.X s ω ∧ reserve M (x+e) ρ s ω=x+e+M.X s ω) ∧
      (min (U x ω) (D (x+e) ω) ≤ (t:WithTop ℝ≥0) →
        reserve M (x+e) ρ t ω=reserve M x π t ω) := by sorry
