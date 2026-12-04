-- Prove2me | Theorems.hex_d0.hex_77.Thm_levyDiscountsWithPositiveOriginAvoidIntermediateSmallValuesV1
-- name    : levyDiscountsWithPositiveOriginAvoidIntermediateSmallValuesV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-03T21:34:20.288909+00:00
-- url     : https://prove2.me/theorems/d077d244-de37-5286-aa27-438e1f6cb7f1
-- title:
--   A positive origin return excludes intermediate discounted hit values nearby
-- statement:
--   A real Lévy process with positive discounted origin return has no sequence of small nonzero levels whose discounted hitting values lie in the stated fixed intermediate band. The regular and irregular origin countable-hitting laws exclude such cluster values.
-- source:
--   Bretagnolle (1971), Theorems 1–3, supporting Kyprianou Chapter 7.

import Mathlib
import Theorems.hex_14.hex_91.Thm_Kyprianou_Ch05_levyRegularCountableHitLimitV1
import Theorems.hex_e0.hex_7e.Thm_Kyprianou_Ch05_levyIrregularCountableHitLimitV1
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology
set_option autoImplicit false
set_option linter.style.haveILetI false

theorem levyDiscountsWithPositiveOriginAvoidIntermediateSmallValuesV1
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (F : Filtration NNReal (inferInstance : MeasurableSpace Ω))
    (X : NNReal → Ω → ℝ) (hX : IsLevyProcess X P)
    (hF : Kyprianou.Ch03.IsCompletedNaturalFiltration P X F)
    (H : ℝ → ℝ≥0∞)
    (hH : ∀ z, H z = ∫⁻ w, ⨆ t : Ioi (0 : NNReal),
      if X t w = z then ENNReal.ofReal (Real.exp (-((t:NNReal):ℝ))) else 0 ∂P)
    (hH1 : ∀ z, H z ≤ 1) (hH0 : 0 < (H 0).toReal) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ x : ℝ, x ≠ 0 → |x| < ε →
      3*((H 0).toReal)^2/8 ≤ (H x).toReal → (H 0).toReal/2 ≤ (H x).toReal := by sorry
