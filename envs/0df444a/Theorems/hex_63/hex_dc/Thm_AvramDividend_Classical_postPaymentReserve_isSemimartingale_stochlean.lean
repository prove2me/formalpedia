-- Prove2me | Theorems.hex_63.hex_dc.Thm_AvramDividend_Classical_postPaymentReserve_isSemimartingale_stochlean
-- name    : AvramDividend.Classical.postPaymentReserve_isSemimartingale_stochlean
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T13:40:45.828763+00:00
-- url     : https://prove2.me/theorems/63dc834f-6516-5512-9dda-141d443c7b6a
-- title:
--   The actual post-payment reserve is a StochLean semimartingale
-- statement:
--   Under the usual conditions on the right-continuous filtration, if the driving Lévy process is a StochLean semimartingale, the actual controlled reserve after payment is a semimartingale for every admissible dividend strategy. In particular, dividend atoms need not vanish. This combines the existing Avram path and adaptation facts with StochLean finite-variation and semimartingale algebra.
-- source:
--   Avram, Palmowski and Pistorius (2007), Proposition 4(i); StochLean, Probability.Process.Semimartingale.Basic and finite-variation semimartingale theorem; Avram right-limit dividend path results.

import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Definitions.hex_56.hex_1c.Def_AvramDividend_Classical_DividendStrategy
import Definitions.hex_5a.hex_37.Def_StochLean_Probability_Process_Semimartingale_Basic_F001
import Definitions.hex_73.hex_84.Def_StochLean_Probability_Process_Filtration_Usual_F001
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology
open AvramDividend.Classical

theorem AvramDividend.Classical.postPaymentReserve_isSemimartingale_stochlean
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕) (x : ℝ)
    (D : ℝ≥0 → Ω → ℝ) (hD : IsDividendStrategy 𝓕 D)
    (hF : 𝓕.rightCont.IsUsual P)
    (hX : IsSemimartingale X.X 𝓕.rightCont P) :
    IsSemimartingale (fun t ω => x + X.X t ω - rightLimit D t ω) 𝓕.rightCont P := by sorry
