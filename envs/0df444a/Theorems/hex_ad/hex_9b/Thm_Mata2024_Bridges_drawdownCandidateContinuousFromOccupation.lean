-- Prove2me | Theorems.hex_ad.hex_9b.Thm_Mata2024_Bridges_drawdownCandidateContinuousFromOccupation
-- name    : Mata2024.Bridges.drawdownCandidateContinuousFromOccupation
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-10T17:35:08.872225+00:00
-- url     : https://prove2.me/theorems/ad9b0d8e-9ebd-554a-b5fc-fd72a2db6296
-- title:
--   Drawdown Candidate Continuous From Occupation
-- statement:
--   Drawdown Candidate Continuous From Occupation. Exact supporting result for the arbitrary-policy dynamic programming principle.
-- source:
--   Mata López et al. (2024), support for regime-switching dividend strategies.

import Definitions.hex_56.hex_ce.Def_Mata2024_RegimeSwitching_Model
import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Function Mata2024
open scoped ENNReal NNReal Topology
noncomputable section
set_option autoImplicit false

theorem Mata2024.Bridges.drawdownCandidateContinuousFromOccupation {Ω : Type} [mΩ : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (F : Filtration ℝ≥0 mΩ) (M : Model P F) (q r β : ℝ)
    (hq : 0 < q) (hr : 0 < r) (hβ : 1 < β) (w : ℝ→ℝ) (hw : Payoff w (q+r) r β)
    (D : ℝ≥0→Ω→ℝ) (hmD : Measurable (fun p : Ω×ℝ => D p.2.toNNReal p.1))
    (hmT : ∀ a, Measurable (fun ω => (Noba2021.firstAbove D a ω : ℝ≥0∞)))
    (hData : ∀ᵐ ω ∂P, ∀ b ≥ 0, (∀ t,upper M b b t ω = b-D t ω) ∧
        strictBelow (upper M b b) 0 ω = Noba2021.firstAbove D b ω)
    (hOcc : downRegular M → ∀ a : ℝ, ∀ᵐ ω ∂P, ∀ᵐ t ∂volume.restrict (Ici (0:ℝ)), D t.toNNReal ω ≠ a)
    (hCont : downRegular M → ∀ a, ∀ᵐ ω ∂P, ContinuousAt (fun b => (Noba2021.firstAbove D b ω : ℝ≥0∞)) a) :
    (∀ b ≥ 0, ContinuousWithinAt (g M (q+r) r β w) (Ici b) b) ∧
      (downRegular M → ContinuousOn (g M (q+r) r β w) (Ici 0)) := by sorry
