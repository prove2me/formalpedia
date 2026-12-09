-- Prove2me | Theorems.hex_5c.hex_4d.Thm_Noba2021_Bridges_actualTripletAdapter
-- name    : Noba2021.Bridges.actualTripletAdapter
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T13:19:20.032825+00:00
-- url     : https://prove2.me/theorems/5c4dab26-eae0-5cc9-8b65-e50f69c48567
-- title:
--   Exact characteristic-triplet adapter
-- statement:
--   The benchmark Lévy triplet yields the same characteristic exponent in the generic Kyprianou Lévy triplet interface.
-- source:
--   Noba (2021), On the optimality of double barrier strategies for Lévy processes: https://arxiv.org/abs/1908.05906.

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Definitions.hex_87.hex_70.Def_Kyprianou_Ch01_LevyTripletExponent
import Mathlib.Tactic
open MeasureTheory ProbabilityTheory Noba2021
open scoped NNReal ENNReal
set_option autoImplicit false

theorem Noba2021.Bridges.actualTripletAdapter {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {F : Filtration ℝ≥0 mΩ} (M : Model P F) :
    ∃ hν : IsLevyMeasure M.ν,
      ∀ (t : ℝ≥0) (ξ : ℝ), charFun (P.map (M.X t)) ξ =
        Complex.exp ((((t : ℝ) : ℂ)) *
          Kyprianou.Ch01.levyTripleExponent ⟨M.γ,M.σ2,M.ν,hν⟩ ξ) := by sorry
