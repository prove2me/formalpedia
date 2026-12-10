-- Prove2me | Theorems.hex_8d.hex_e8.Thm_Mata2024_Bridges_killedOccupationMeasureReadback
-- name    : Mata2024.Bridges.killedOccupationMeasureReadback
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-10T19:18:44.250042+00:00
-- url     : https://prove2.me/theorems/8de85a2a-938f-5f6c-8824-3ea94dbf8729
-- title:
--   KilledOccupationMeasureReadback
-- statement:
--   Exact Lean-checked bridge used in one-sided reflected occupation regularity.
-- source:
--   Mata López et al. (2024), support for regime-switching dividend strategies.

import Theorems.hex_3b.hex_0f.Thm_Noba2021_Bridges_weightedKilledOccupationTest
import Definitions.hex_c8.hex_47.Def_Kyprianou_Ch08_StageCFoundation_B
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Kyprianou.Ch08 Kyprianou.Ch08.StageB Classical
open scoped ENNReal NNReal
set_option autoImplicit false

theorem Mata2024.Bridges.killedOccupationMeasureReadback {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : ℝ≥0 → Ω → ℝ) (hX : Measurable (fun p : ℝ≥0×Ω => X p.1 p.2))
    (q : ℝ) (T : Ω→WithTop ℝ≥0) (hT : Measurable (fun ω => (T ω:ℝ≥0∞)))
    (U : Measure ℝ)
    (hU : ∀ B : Set ℝ, MeasurableSet B →
      U B=∫⁻ s : ℝ≥0, ENNReal.ofReal (Real.exp (-q*(s:ℝ)))*
        P {ω | (s:WithTop ℝ≥0)<T ω ∧ X s ω∈B} ∂positiveTimeLebesgue)
    (H : ℝ→ℝ≥0∞) (hH : Measurable H) :
    (∫⁻ ω, ∫⁻ t in Ici (0:ℝ),
      if (Real.toNNReal t:WithTop ℝ≥0) < T ω
      then ENNReal.ofReal (Real.exp (-q*t))*H (X (Real.toNNReal t) ω) else 0
      ∂(volume : Measure ℝ) ∂P) = ∫⁻ y,H y ∂U := by sorry
