-- Prove2me | Theorems.hex_48.hex_e7.Thm_AvramDividend_Classical_levy_isSemimartingale_of_compensated_exponential_stochlean
-- name    : AvramDividend.Classical.levy_isSemimartingale_of_compensated_exponential_stochlean
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T14:39:26.302986+00:00
-- url     : https://prove2.me/theorems/48e7e115-7c73-5ab7-8928-fcd6c887cef2
-- title:
--   Recover the original Lévy semimartingale from its compensated exponential
-- statement:
--   Assume the compensated exponential at parameter one is a StochLean semimartingale in the usual filtration G to which the original driving process is adapted. At each deterministic horizon the measurable lower-tail exceptional sets have vanishing probability. On their complements the compensated exponential is bounded below by exp(−n−T|ψ(1)|). A globally C² extension of the logarithm on that half-line, applied to the exponential, plus the deterministic drift tψ(1), is a semimartingale by StochLean smooth composition and finite-variation closure. It agrees with the original Lévy path throughout the horizon outside the exceptional set. The proved compact-horizon agreement lemma yields the semimartingale property for the original process. No finite jump activity or second moment of the original Lévy process is assumed.
-- source:
--   Avram, Palmowski and Pistorius (2007), Proposition 4(i); StochLean smooth composition; compact-horizon agreement lemma cd3f36e4-3a87-59cf-8247-e556f5391b0f.

import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Definitions.hex_5a.hex_37.Def_StochLean_Probability_Process_Semimartingale_Basic_F001
import Definitions.hex_73.hex_84.Def_StochLean_Probability_Process_Filtration_Usual_F001
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology
open AvramDividend.Classical

theorem AvramDividend.Classical.levy_isSemimartingale_of_compensated_exponential_stochlean
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {F G : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P F) (hG : G.IsUsual P)
    (ha : Adapted G X.X)
    (hExp : IsSemimartingale
      (fun t ω => Real.exp (X.X t ω - (t : ℝ) * X.ψ 1)) G P) :
    IsSemimartingale X.X G P := by sorry
