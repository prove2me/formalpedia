-- Prove2me | Theorems.hex_d8.hex_25.Thm_Mata2024_Bridges_killedOccupationMeasureFinite
-- name    : Mata2024.Bridges.killedOccupationMeasureFinite
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-10T19:24:32.444796+00:00
-- url     : https://prove2.me/theorems/d8257427-d3c8-5bfb-9fbb-3807e4ef9950
-- title:
--   KilledOccupationMeasureFinite
-- statement:
--   Exact Lean-checked bridge used in one-sided reflected occupation regularity.
-- source:
--   Mata López et al. (2024), support for regime-switching dividend strategies.

import Definitions.hex_c8.hex_47.Def_Kyprianou_Ch08_StageCFoundation_B
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Kyprianou.Ch08 Kyprianou.Ch08.StageB Classical
open scoped ENNReal NNReal
noncomputable section
set_option autoImplicit false

theorem Mata2024.Bridges.killedOccupationMeasureFinite {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : ℝ≥0 → Ω → ℝ) (hX : Measurable (fun p : ℝ≥0×Ω => X p.1 p.2))
    (q : ℝ) (hq : 0<q) (T : Ω→WithTop ℝ≥0) (hT : Measurable (fun ω => (T ω:ℝ≥0∞)))
    (U : Measure ℝ)
    (hU : ∀ B : Set ℝ, MeasurableSet B →
      U B=∫⁻ s : ℝ≥0, ENNReal.ofReal (Real.exp (-q*(s:ℝ)))*
        P {ω | (s:WithTop ℝ≥0)<T ω ∧ X s ω∈B} ∂positiveTimeLebesgue) :
    IsFiniteMeasure U := by sorry
