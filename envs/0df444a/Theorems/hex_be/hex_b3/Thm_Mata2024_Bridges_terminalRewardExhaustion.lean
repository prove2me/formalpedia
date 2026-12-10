-- Prove2me | Theorems.hex_be.hex_b3.Thm_Mata2024_Bridges_terminalRewardExhaustion
-- name    : Mata2024.Bridges.terminalRewardExhaustion
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-10T15:16:23.49062+00:00
-- url     : https://prove2.me/theorems/beb3bd7f-6eb8-58d7-8150-4f8b068d1555
-- title:
--   Exhaustion of the positive terminal-payoff integral
-- statement:
--   As the time horizon increases, the accumulated positive reward converges monotonically to the full discounted reward, using a jointly measurable reserve version.
-- source:
--   Mata López et al. (2024), support for regime-switching dividend strategies.

import Definitions.hex_56.hex_ce.Def_Mata2024_RegimeSwitching_Model
import Theorems.hex_86.hex_2b.Thm_Noba2021_Bridges_realReserveMeasurableCadlagVersion
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Mata2024
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false

theorem Mata2024.Bridges.terminalRewardExhaustion {Ω : Type} [mΩ : MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (F : Filtration ℝ≥0 mΩ) (M : Model P F)
    (θ x : ℝ) (π : Policy Ω) (hp : Admissible M θ x π)
    (w : ℝ → ℝ) (hw : ContinuousOn w (Ici 0)) :
    Tendsto (fun n : ℕ => ∫⁻ ω, ∫⁻ t in Icc 0 (n:ℝ),
        ENNReal.ofReal (Real.exp (-θ*t)*w (reserve M x π t.toNNReal ω)) ∂volume ∂P)
      atTop (𝓝 (∫⁻ ω, ∫⁻ t in Ici (0:ℝ), ENNReal.ofReal (Real.exp (-θ*t) *
        w (reserve M x π t.toNNReal ω)) ∂volume ∂P)) := by sorry
