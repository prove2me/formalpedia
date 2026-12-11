-- Prove2me | Theorems.hex_76.hex_9a.Thm_Mata2024_Bridges_switchWeightedSegmentMean
-- name    : Mata2024.Bridges.switchWeightedSegmentMean
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-10T19:44:24.650289+00:00
-- url     : https://prove2.me/theorems/769ab894-ed6c-534a-850a-81ec52421489
-- title:
--   Uniform discounted moment for a fixed regime transition
-- statement:
--   Combining linear first-moment growth, hold disintegration and the transition-mark moment bounds the integrated segment cost by its epoch discount.
-- source:
--   Mata López et al. (2024), support for regime-switching dividend strategies.

import Definitions.hex_56.hex_ce.Def_Mata2024_RegimeSwitching_Model
import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Mata2024
open scoped NNReal ENNReal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 960000

theorem Mata2024.Bridges.switchWeightedSegmentMean {Ω E : Type} [mΩ : MeasurableSpace Ω] [Fintype E] [DecidableEq E]
    [MeasurableSpace E] (S : SwitchingModel E Ω) (hS : SwitchStanding S)
    (i j k : E) (hjk : j ≠ k) (a : ℝ) :
    let G := fun z : ℝ≥0 × (ℝ≥0 → ℝ) =>
      ∑ l ∈ Finset.range (⌊(z.1 : ℝ)⌋₊+1), ⨆ r : ℚ, ENNReal.ofReal
        (|z.2 ((l : ℝ≥0)+min 1 (Real.toNNReal (r : ℝ)))-z.2 l|)
    let W := fun (n : ℕ) (ω : Ω) => ENNReal.ofReal (Real.exp (-a*(epoch S n ω : ℝ)))
    ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ n : ℕ,
      (∫⁻ ω in {ω | S.state n ω = j ∧ S.state (n+1) ω = k},
        W n ω * (G (S.hold n ω,S.driver (n,j) ω) +
          ENNReal.ofReal (|S.mark (n,j,k) ω|)) ∂S.Pmap i)
      ≤ C * ∫⁻ ω, W n ω ∂S.Pmap i := by sorry
