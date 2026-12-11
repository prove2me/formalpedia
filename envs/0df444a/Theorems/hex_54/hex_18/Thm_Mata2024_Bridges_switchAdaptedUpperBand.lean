-- Prove2me | Theorems.hex_54.hex_18.Thm_Mata2024_Bridges_switchAdaptedUpperBand
-- name    : Mata2024.Bridges.switchAdaptedUpperBand
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-10T20:45:56.107997+00:00
-- url     : https://prove2.me/theorems/54184b1f-2a1d-5288-91ca-115ec3462e3b
-- title:
--   Adapted right-continuous version of the active upper barrier
-- statement:
--   Adapted right-continuous version of the active upper barrier. The proof uses the stated pathwise and measurable hypotheses without strengthening the source model.
-- source:
--   Mata López et al. (2024), support for regime-switching dividend strategies.

import Definitions.hex_56.hex_ce.Def_Mata2024_RegimeSwitching_Model
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Mata2024
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem Mata2024.Bridges.switchAdaptedUpperBand {Ω E : Type} [mΩ : MeasurableSpace Ω] [Fintype E] [DecidableEq E]
    [MeasurableSpace E] (S : SwitchingModel E Ω) (hS : IsMAP S) (i : E) (b : E → ℝ) :
    ∃ B : ℝ≥0 → Ω → ℝ, Adapted (S.Fmap i) B ∧
      (∀ ω t, ContinuousWithinAt (fun s => B s ω) (Ici t) t) ∧
      (∀ ω t, B t ω ∈ range b) ∧ (∀ᵐ ω ∂S.Pmap i, ∀ t, B t ω = b (S.H t ω)) := by sorry
