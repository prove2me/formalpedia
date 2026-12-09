-- Prove2me | Theorems.hex_5d.hex_77.Thm_Noba2021_Bridges_adaptedBVModification
-- name    : Noba2021.Bridges.adaptedBVModification
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T13:35:45.331862+00:00
-- url     : https://prove2.me/theorems/5d772495-1cdf-57d2-9b6a-5bd0f1e37270
-- title:
--   Adapted everywhere càdlàg bounded-variation modification
-- statement:
--   On a common null set replace the process by zero, preserving adaptedness and obtaining a càdlàg bounded-variation input on all paths.
-- source:
--   Noba (2021), On the optimality of double barrier strategies for Lévy processes: https://arxiv.org/abs/1908.05906.

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Theorems.hex_19.hex_32.Thm_Noba2021_Bridges_actualBoundedVariation
import Mathlib.Tactic
open MeasureTheory ProbabilityTheory Set Filter
open Noba2021
open scoped NNReal
set_option autoImplicit false

theorem Noba2021.Bridges.adaptedBVModification {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ} (M : Model P F) (hBV : BV M) :
    ∃ Z : ℝ≥0 → Ω → ℝ, Adapted F Z ∧ Z 0 = (fun _ => 0) ∧
      (∀ ω, IsCadlag (fun t => Z t ω) ∧ LocallyBoundedVariationOn (fun t => Z t ω) univ) ∧
      (∀ᵐ ω ∂P, ∀ t, Z t ω = M.X t ω) := by sorry
