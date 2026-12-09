-- Prove2me | Theorems.hex_8f.hex_29.Thm_Noba2021_Bridges_zeroBandCumulativeSequence
-- name    : Noba2021.Bridges.zeroBandCumulativeSequence
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T14:44:25.817792+00:00
-- url     : https://prove2.me/theorems/8f29f8ef-2238-5936-a12d-a42a74b7c4ab
-- title:
--   Cumulative regulator convergence as the band closes
-- statement:
--   Small positive-width reflection converges pointwise in both cash paths to the zero-width Jordan policy.
-- source:
--   Noba (2021), On the optimality of double barrier strategies for Lévy processes: https://arxiv.org/abs/1908.05906.

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Theorems.hex_b4.hex_d0.Thm_Noba2021_reflection_exists
import Theorems.hex_df.hex_de.Thm_Noba2021_barrier_perturbation
import Theorems.hex_19.hex_32.Thm_Noba2021_Bridges_actualBoundedVariation
import Theorems.hex_d2.hex_51.Thm_Noba2021_Bridges_barrierTimeZeroClip
import Theorems.hex_b8.hex_52.Thm_Noba2021_Bridges_zeroBarrierCashTotalVariation
import Theorems.hex_1f.hex_22.Thm_Noba2021_Bridges_zeroPathExtendedVariation
import Theorems.hex_03.hex_f2.Thm_Noba2021_Bridges_policyBarrierPathBundle
import Theorems.hex_65.hex_27.Thm_Noba2021_Bridges_variationBoundFromMonotonePair
import Theorems.hex_54.hex_f0.Thm_Noba2021_Bridges_twoCashLimitsOfVariationLower
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Noba2021
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem Noba2021.Bridges.zeroBandCumulativeSequence {Ω : Type} [mΩ : MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (F : Filtration ℝ≥0 mΩ) (M : Model P F)
    (x : ℝ) (hBV : BV M) (a : ℕ → ℝ) (ha : ∀ i, 0 < a i)
    (hT : Tendsto a atTop (𝓝 0)) :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0,
      Tendsto (fun n => (barrier M (a n) x).L t ω) atTop (𝓝 ((barrier M 0 x).L t ω)) ∧
      Tendsto (fun n => (barrier M (a n) x).R t ω) atTop (𝓝 ((barrier M 0 x).R t ω)) ∧
      ∀ n, (barrier M (a n) x).L t ω ≤ (barrier M 0 x).L t ω ∧
        (barrier M (a n) x).R t ω ≤ (barrier M 0 x).R t ω := by sorry
