-- Prove2me | Theorems.hex_81.hex_20.Thm_AvramDividend_Classical_postPaymentDividend_stieltjes_components_eq_dividendMeasure
-- name    : AvramDividend.Classical.postPaymentDividend_stieltjes_components_eq_dividendMeasure
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T15:09:06.020503+00:00
-- url     : https://prove2.me/theorems/8120b64b-5ae3-5bf4-9188-c6f9e9f4de3f
-- title:
--   Identify StochLean dividend Stieltjes components with the original Avram dividend measure
-- statement:
--   For the original nondecreasing right-limit dividend path, total variation on each initial compact interval equals its endpoint increment. The positive variation Stieltjes function is therefore the path minus its initial value, and the negative variation function is identically zero. The pushforward to real time of the positive Stieltjes measure restricted to positive times agrees on every real half-open interval with the original dividend measure restricted to positive times. This follows by clipping the interval endpoints at zero and using the proved exact dividend increment formula. Locally finite interval uniqueness of measures gives equality. The initial dividend atom is separate and remains governed by Avram's existing singleton formula.
-- source:
--   AvramDividend.Classical.dividendMeasure_Ioc_rightLimit (f9211de0-c48b-4907-aaf9-e9774b5831ef); StochLean pathTotalVariation_eq (99abd7df-5a70-408f-b0e2-a8a8a4a60ddc); Mathlib measure interval extensionality at the pinned revision.

import Definitions.hex_56.hex_1c.Def_AvramDividend_Classical_DividendStrategy
import Definitions.hex_9a.hex_eb.Def_StochLean_Analysis_PathVariation_Stieltjes_F002
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Measure.Map
open MeasureTheory Filter Set StochLean
open scoped NNReal ENNReal Topology
open AvramDividend.Classical

theorem AvramDividend.Classical.postPaymentDividend_stieltjes_components_eq_dividendMeasure
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {F : Filtration ℝ≥0 mΩ}
    (D : ℝ≥0 → Ω → ℝ) (hD : IsDividendStrategy F D) (ω : Ω) :
    let z : ℝ≥0 → ℝ := fun t => rightLimit D t ω
    ∃ (hv : LocallyBoundedVariationOn z univ)
      (hr : ∀ t, ContinuousWithinAt z (Ici t) t),
      Measure.map (fun t : ℝ≥0 => (t : ℝ))
        ((positiveVariationStieltjes z hv hr).measure.restrict (Ioi 0)) =
          (dividendMeasure D ω).restrict (Ioi 0) ∧
      (negativeVariationStieltjes z hv hr).measure = 0 := by sorry
