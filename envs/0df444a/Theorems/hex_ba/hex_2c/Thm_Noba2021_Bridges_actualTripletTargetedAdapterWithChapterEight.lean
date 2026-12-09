-- Prove2me | Theorems.hex_ba.hex_2c.Thm_Noba2021_Bridges_actualTripletTargetedAdapterWithChapterEight
-- name    : Noba2021.Bridges.actualTripletTargetedAdapterWithChapterEight
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T20:10:05.058832+00:00
-- url     : https://prove2.me/theorems/ba2c4df2-2cbb-5250-bd75-3fb0b17e93e9
-- title:
--   Chapter 8 compatible ActualTripletTargetedAdapter
-- statement:
--   Use exactly the standard Chapter 8 exponent definition for the same Lévy process construction.
-- source:
--   Noba (2021), support for optimal double-barrier strategies.

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Definitions.hex_87.hex_70.Def_Kyprianou_Ch01_LevyTripletExponent
import Mathlib.Tactic
open MeasureTheory ProbabilityTheory Noba2021
open scoped NNReal ENNReal
set_option autoImplicit false

theorem Noba2021.Bridges.actualTripletTargetedAdapterWithChapterEight {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {F : Filtration ℝ≥0 mΩ} (M : Model P F) :
    ∃ hν : IsLevyMeasure M.ν,
      ∀ (t : ℝ≥0) (ξ : ℝ), charFun (P.map (M.X t)) ξ =
        Complex.exp ((((t : ℝ) : ℂ)) *
          Kyprianou.Ch01.levyTripleExponent ⟨M.γ,M.σ2,M.ν,hν⟩ ξ) := by sorry
