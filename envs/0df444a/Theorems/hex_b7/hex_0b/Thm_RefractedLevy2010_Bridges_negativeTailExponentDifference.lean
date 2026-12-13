-- Prove2me | Theorems.hex_b7.hex_0b.Thm_RefractedLevy2010_Bridges_negativeTailExponentDifference
-- name    : RefractedLevy2010.Bridges.negativeTailExponentDifference
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-13T15:40:47.883264+00:00
-- url     : https://prove2.me/theorems/b70b3275-a2b7-519c-9786-5ac0146c9dc7
-- title:
--   Exact Laplace difference of negative jump tails without a finite first moment
-- statement:
--   Exact Laplace difference of negative jump tails without a finite first moment.
-- source:
--   Kyprianou and Loeffen (2010), support for Lemma 12 and Proposition 15.

import Mathlib
import Definitions.hex_13.hex_2a.Def_RefractedLevy2010_Model
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Definitions.hex_3a.hex_2b.Def_LeanLevy_Levy_LevyMeasure

open MeasureTheory ProbabilityTheory Set Filter AvramDividend.Classical RefractedLevy2010
open scoped NNReal ENNReal
noncomputable section

theorem RefractedLevy2010.Bridges.negativeTailExponentDifference {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (X : SpectrallyNegativeLevy P 𝓕)
    (r θ : ℝ) (hr : 0<r) (ht : r≤θ) :
    let g (y : ℝ) := (Real.exp (-r*y)-Real.exp (-θ*y))*(X.ν (Iio (-y))).toReal
    IntegrableOn g (Ioi 0) ∧
      (∫ y in Ioi (0:ℝ),g y) = X.ψ θ/θ-X.ψ r/r-X.σ^2/2*(θ-r)  := by sorry
