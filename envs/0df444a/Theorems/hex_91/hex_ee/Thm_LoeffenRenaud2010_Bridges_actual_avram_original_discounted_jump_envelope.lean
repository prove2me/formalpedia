-- Prove2me | Theorems.hex_91.hex_ee.Thm_LoeffenRenaud2010_Bridges_actual_avram_original_discounted_jump_envelope
-- name    : LoeffenRenaud2010.Bridges.actual_avram_original_discounted_jump_envelope
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T09:50:02.184489+00:00
-- url     : https://prove2.me/theorems/91ee5e83-29e6-5f0b-bc50-96036ff82d81
-- title:
--   The discounted jump envelope on the original probability space
-- statement:
--   Construct the envelope on the small canonical path space, then transfer its finite integral and its pathwise identity to the original law.
-- source:
--   Loeffen and Renaud (2010), support for Lemma 2.2.

import Definitions.hex_8a.hex_11.Def_LoeffenRenaud2010_Model
import Mathlib.MeasureTheory.Integral.Lebesgue.Map

open MeasureTheory ProbabilityTheory Set Filter AvramDividend.Classical
open scoped ENNReal NNReal
set_option autoImplicit false

theorem LoeffenRenaud2010.Bridges.actual_avram_original_discounted_jump_envelope {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (X : SpectrallyNegativeLevy P 𝓕)
    (hmean : LoeffenRenaud2010.finiteMean X.ν) (a : ℝ) (ha : 0 < a) :
    ∃ B : Ω → ℝ≥0∞, Measurable B ∧ (∫⁻ w, B w ∂P) < ⊤ ∧
      ∀ w,
        let j := fun t : ℝ≥0 => X.X t w - Function.leftLim (fun s => X.X s w) t
        B w = ∫⁻ p, ((Iic (-1 : ℝ)).indicator (fun z => ENNReal.ofReal (-z)) p.2) *
          ENNReal.ofReal (Real.exp (-a * (p.1 : ℝ)))
          ∂((Measure.count.restrict {s : ℝ≥0 | 0 < s ∧ j s ≠ 0}).map (fun s => (s,j s))) := by
  sorry
