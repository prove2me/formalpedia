-- Prove2me | Theorems.hex_b8.hex_52.Thm_Noba2021_Bridges_zeroBarrierCashTotalVariation
-- name    : Noba2021.Bridges.zeroBarrierCashTotalVariation
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T14:09:13.056808+00:00
-- url     : https://prove2.me/theorems/b852d3c7-d993-56d9-a653-69847375ea70
-- title:
--   Zero-width cumulative cash equals total variation plus initial reserve
-- statement:
--   The Jordan regulators exhaust exactly the actual path total variation and initial absolute reserve.
-- source:
--   Noba (2021), On the optimality of double barrier strategies for Lévy processes: https://arxiv.org/abs/1908.05906.

import Theorems.hex_b4.hex_d0.Thm_Noba2021_reflection_exists
import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Theorems.hex_5d.hex_77.Thm_Noba2021_Bridges_adaptedBVModification
import Theorems.hex_2c.hex_43.Thm_Noba2021_Bridges_adaptedVariationFromDyadic
import Theorems.hex_48.hex_5a.Thm_Noba2021_Bridges_zeroBarrierVariationPair
import Theorems.hex_bd.hex_71.Thm_Noba2021_Bridges_zeroBarrierPathJordan
import Theorems.hex_1c.hex_89.Thm_Noba2021_Bridges_policyRegulatorStieltjes
import Theorems.hex_ba.hex_48.Thm_Noba2021_Bridges_atomStieltjesBridge
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Noba2021
open scoped NNReal ENNReal
set_option autoImplicit false

theorem Noba2021.Bridges.zeroBarrierCashTotalVariation {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ} (M : Model P F) (x : ℝ)
    (hBV : BV M) :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0,
      (barrier M 0 x).L t ω + (barrier M 0 x).R t ω =
        variationOnFromTo (fun s => M.X s ω) univ 0 t + |x| := by sorry
