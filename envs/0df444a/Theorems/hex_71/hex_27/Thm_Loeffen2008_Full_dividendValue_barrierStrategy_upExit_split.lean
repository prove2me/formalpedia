-- Prove2me | Theorems.hex_71.hex_27.Thm_Loeffen2008_Full_dividendValue_barrierStrategy_upExit_split
-- name    : Loeffen2008.Full.dividendValue_barrierStrategy_upExit_split
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-30T07:32:56.94101+00:00
-- url     : https://prove2.me/theorems/712700f1-2fd6-5d86-97fa-e52b2e1425a3
-- title:
--   Strong Markov dividend factorisation without moment assumptions
-- statement:
--   The expected discounted barrier dividends below a positive barrier factor into the killed first-upcrossing discount and the expected barrier dividends starting at the barrier, for any original spectrally negative Lévy process.
-- source:
--   Source generalisation of AvramDividend.Classical.dividendValue_barrierStrategy_upExit_split_of_standing (79978d61-9d1f-4b20-b8a5-114797a8e380); Loeffen (2008), Proposition 1.

import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Definitions.hex_e6.hex_61.Def_AvramDividend_Classical_ScaleFunction
import Definitions.hex_56.hex_1c.Def_AvramDividend_Classical_DividendStrategy
open MeasureTheory ProbabilityTheory Set Filter AvramDividend.Classical
open scoped NNReal ENNReal Topology BigOperators
noncomputable section
set_option autoImplicit false

theorem Loeffen2008.Full.dividendValue_barrierStrategy_upExit_split
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕) (q : ℝ) (hq : 0 < q)
    (a x : ℝ) (ha : 0 < a) (hx0 : 0 ≤ x) (hxa : x ≤ a) :
    dividendValue X q x (barrierStrategy X x a) =
      (∫⁻ ω,
        if (⨅ (t : ℝ≥0) (_ : a - x < X.X t ω), (t : ℝ≥0∞)) <
            (⨅ (t : ℝ≥0) (_ : X.X t ω < -x), (t : ℝ≥0∞)) then
          ENNReal.ofReal
            (Real.exp (-(q * ENNReal.toReal
              (⨅ (t : ℝ≥0) (_ : a - x < X.X t ω), (t : ℝ≥0∞)))))
        else 0 ∂P) * dividendValue X q a (barrierStrategy X a a) := by sorry
