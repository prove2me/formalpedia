-- Prove2me | Theorems.hex_cc.hex_b0.Thm_AvramDividend_Classical_levy_compensated_exponential_isSemimartingale_stochlean
-- name    : AvramDividend.Classical.levy_compensated_exponential_isSemimartingale_stochlean
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T14:05:06.245441+00:00
-- url     : https://prove2.me/theorems/ccb03ce4-ded1-592d-abfe-34fdbdd7ddac
-- title:
--   The compensated Lévy exponential is a StochLean semimartingale
-- statement:
--   For a spectrally negative Lévy process under the usual filtration conditions, its compensated exponential at any nonnegative parameter is a càdlàg square-integrable martingale and hence a StochLean semimartingale. The pathwise regularity follows from the original Lévy path conditions; its square integrability follows from the Laplace identity at twice the parameter. This is an input for logarithmic localisation of the original reserve process and does not assume finite jump activity.
-- source:
--   Avram, Palmowski and Pistorius (2007), Section 2; AvramDividend.Classical.levy_compensated_exponential_martingale (b707e3a2-56a3-4a7b-af9e-53cba9e3731b); StochLean MeasureTheory.Martingale.isSemimartingale_of_memLp (ad4f11b0-09c0-5231-ae73-d8e0be1f548d).

import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Definitions.hex_5a.hex_37.Def_StochLean_Probability_Process_Semimartingale_Basic_F001
import Definitions.hex_73.hex_84.Def_StochLean_Probability_Process_Filtration_Usual_F001
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology
open AvramDividend.Classical

theorem AvramDividend.Classical.levy_compensated_exponential_isSemimartingale_stochlean
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {𝓕 : Filtration ℝ≥0 mΩ}
    [SigmaFiniteFiltration P 𝓕]
    (X : SpectrallyNegativeLevy P 𝓕)
    (hF : 𝓕.IsUsual P) (θ : ℝ) (hθ : 0 ≤ θ) :
    IsSemimartingale (fun t ω =>
      Real.exp (θ * X.X t ω - (t : ℝ) * X.ψ θ)) 𝓕 P := by sorry
