-- Prove2me | Theorems.hex_aa.hex_94.Thm_AvramDividend_Classical_levy_isSemimartingale_rightCont_stochlean
-- name    : AvramDividend.Classical.levy_isSemimartingale_rightCont_stochlean
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T14:55:24.073003+00:00
-- url     : https://prove2.me/theorems/aa94c6b4-0fe2-5b37-a601-f18dfc394945
-- title:
--   Original spectrally negative Lévy process is a StochLean semimartingale in the usual right-continuation
-- statement:
--   The compensated exponential is a martingale in the right-continuation filtration by the dedicated Avram bridge. Its paths are càdlàg and its slices are square integrable by the Laplace hypothesis at parameter two. The StochLean square-integrable martingale theorem makes it a semimartingale. Applying the logarithmic recovery theorem in the usual right-continuation filtration gives the original driving process semimartingale property. This avoids finite-activity and moment assumptions on the untransformed driver.
-- source:
--   Avram, Palmowski and Pistorius (2007), Proposition 4(i); StochLean square-integrable martingale semimartingale result; right-continuation martingale df55b3bc-b5b3-5b20-bff1-b7e3a12897be; logarithmic recovery 48e7e115-7c73-5ab7-8928-fcd6c887cef2.

import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Definitions.hex_5a.hex_37.Def_StochLean_Probability_Process_Semimartingale_Basic_F001
import Definitions.hex_73.hex_84.Def_StochLean_Probability_Process_Filtration_Usual_F001
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology
open AvramDividend.Classical

theorem AvramDividend.Classical.levy_isSemimartingale_rightCont_stochlean
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {F : Filtration ℝ≥0 mΩ}
    [SigmaFiniteFiltration P F.rightCont]
    (X : SpectrallyNegativeLevy P F) (hF : F.rightCont.IsUsual P) :
    IsSemimartingale X.X F.rightCont P := by sorry
