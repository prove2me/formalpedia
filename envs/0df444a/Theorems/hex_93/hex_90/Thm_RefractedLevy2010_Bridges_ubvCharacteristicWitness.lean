-- Prove2me | Theorems.hex_93.hex_90.Thm_RefractedLevy2010_Bridges_ubvCharacteristicWitness
-- name    : RefractedLevy2010.Bridges.ubvCharacteristicWitness
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-13T11:24:53.798534+00:00
-- url     : https://prove2.me/theorems/9390674f-fd84-5fdf-b09e-68871507f1da
-- title:
--   Exact marginal exponent with infinite small-jump variation
-- statement:
--   Match the canonical exponent to the original filtered driver. Quadratic asymptotics identify zero Gaussian variance, and linear asymptotics exclude a finite small-jump first moment.
-- source:
--   Kyprianou and Loeffen (2010), support for Lemma 12 and Proposition 15.

import Definitions.hex_13.hex_2a.Def_RefractedLevy2010_Model
import Definitions.hex_87.hex_70.Def_Kyprianou_Ch01_LevyTripletExponent
open MeasureTheory ProbabilityTheory Filter Set AvramDividend.Classical
open scoped NNReal ENNReal Topology

theorem RefractedLevy2010.Bridges.ubvCharacteristicWitness {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (X : SpectrallyNegativeLevy P 𝓕)
    (θ : ℝ) (hθ : 0 ≤ θ) (hθp : 0 < X.ψ θ) (hσ : X.σ = 0)
    (hUBV : ¬ X.BoundedVariation) :
    ∃ T : LevyKhintchineTriple, T.gaussianVariance = 0 ∧ T.levyMeasure (Ici 0) = 0 ∧
      (∫⁻ y in Ioo (-1 : ℝ) 0, ENNReal.ofReal |y| ∂T.levyMeasure) = ⊤ ∧
      ∀ (t : ℝ≥0) (ξ : ℝ), charFun (P.map (X.X t)) ξ =
        Complex.exp (((t : ℝ) : ℂ) * Kyprianou.Ch01.levyTripleExponent T ξ)  := by sorry
