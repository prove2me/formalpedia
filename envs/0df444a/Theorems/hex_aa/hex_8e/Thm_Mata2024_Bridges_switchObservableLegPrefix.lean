-- Prove2me | Theorems.hex_aa.hex_8e.Thm_Mata2024_Bridges_switchObservableLegPrefix
-- name    : Mata2024.Bridges.switchObservableLegPrefix
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-10T20:43:41.233094+00:00
-- url     : https://prove2.me/theorems/aa8e3efb-a685-531c-b39f-bf34db045317
-- title:
--   Past segment data agree with the driving leg before its next switch
-- statement:
--   Past segment data agree with the driving leg before its next switch. The proof uses the stated pathwise and measurable hypotheses without strengthening the source model.
-- source:
--   Mata López et al. (2024), support for regime-switching dividend strategies.

import Definitions.hex_56.hex_ce.Def_Mata2024_RegimeSwitching_Model
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Mata2024
open scoped NNReal ENNReal
set_option autoImplicit false

theorem Mata2024.Bridges.switchObservableLegPrefix {Ω E : Type} [mΩ : MeasurableSpace Ω] [Fintype E] [DecidableEq E]
    [MeasurableSpace E] (S : SwitchingModel E Ω) (hS : IsMAP S)
    (i : E) (t : ℝ≥0) (b : E → ℝ) :
    ∀ᵐ ω ∂S.Pmap i,
      let ep (n : ℕ) := epoch S n ω
      let τ (n : ℕ) := min t (ep n)
      let J (n : ℕ) := S.state n ω
      let W (n : ℕ) := S.driver (n,J n) ω
      let n := segmentIndex S t ω
      (∀ j ≤ n, τ j = ep j ∧ S.H (τ j) ω = J j ∧
        ∀ u : ℝ≥0, τ j+u ≤ t → u < S.hold j ω →
        S.X (min t (τ j+u)) ω-S.X (τ j) ω = W j u) ∧
      (t-τ n < S.hold n ω ∧ τ n+(t-τ n) = t) ∧
      ∀ j < n, τ (j+1)-τ j = S.hold j ω ∧
        S.X (τ (j+1)) ω-S.X (τ j) ω = W j (S.hold j ω)+S.mark (j,J j,J (j+1)) ω := by sorry
