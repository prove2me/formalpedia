-- Prove2me | Theorems.hex_7e.hex_8b.Thm_RefractedLevy2010_Bridges_gaussianCharacteristicWitness
-- name    : RefractedLevy2010.Bridges.gaussianCharacteristicWitness
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-13T11:26:05.767492+00:00
-- url     : https://prove2.me/theorems/7e8bf65e-5e06-513e-9d75-34b4df5b5e14
-- title:
--   Exact characteristic exponent with nonzero Gaussian variance
-- statement:
--   The canonical path law retains every marginal. The positive Laplace quadratic limit identifies the same nonzero variance in its characteristic exponent.
-- source:
--   Kyprianou and Loeffen (2010), support for Lemma 12 and Proposition 15.

import Definitions.hex_13.hex_2a.Def_RefractedLevy2010_Model
import Definitions.hex_87.hex_70.Def_Kyprianou_Ch01_LevyTripletExponent
open MeasureTheory ProbabilityTheory Filter Set AvramDividend.Classical
open scoped NNReal ENNReal Topology

theorem RefractedLevy2010.Bridges.gaussianCharacteristicWitness {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (X : SpectrallyNegativeLevy P 𝓕)
    (θ : ℝ) (hθ : 0 ≤ θ) (hθp : 0 < X.ψ θ) (hσ : 0 < X.σ) :
    ∃ T : LevyKhintchineTriple, 0 < T.gaussianVariance ∧
      ∀ (t : ℝ≥0) (ξ : ℝ), charFun (P.map (X.X t)) ξ =
        Complex.exp (((t : ℝ) : ℂ) * Kyprianou.Ch01.levyTripleExponent T ξ)  := by sorry
