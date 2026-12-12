-- Prove2me | Theorems.hex_d4.hex_f4.Thm_ExPostPrivacy_pure_dp_renyi
-- name    : ExPostPrivacy.pure_dp_renyi
-- status  : Proved
-- author  : @madhavs
-- created : 2026-12-12T04:34:18.934483+00:00
-- url     : https://prove2.me/theorems/d4f410b6-a4df-5bdc-a70a-699667f42477
-- title:
--   Rényi bound for laws with bounded likelihood ratio
-- statement:
--   Suppose two probability laws dominate one another up to a factor $e^ε$ with $ε≥0$. Then at every order $a>1$ the Rényi divergence from the first law to the second is at most $aε^2/2$.
-- source:
--   Supporting result for Rogers et al. https://arxiv.org/pdf/2306.13824 Lemma 2.3. This is an auxiliary statement in the textbook formalization.

import Definitions.hex_b8.hex_21.Def_ExPostPrivacy_Accounting

open MeasureTheory ProbabilityTheory ZCDPtoGDP.Sharp
open scoped ProbabilityTheory ENNReal NNReal

namespace ExPostPrivacy

theorem pure_dp_renyi {Y : Type} [MeasurableSpace Y] (U V : Measure Y)
    [IsProbabilityMeasure U] [IsProbabilityMeasure V] (ε a : ℝ) (he : 0 ≤ ε) (ha : 1 < a)
    (hu : U ≤ ENNReal.ofReal (Real.exp ε) • V) (hv : V ≤ ENNReal.ofReal (Real.exp ε) • U) :
    renyiDiv a U V ≤ ((ε^2/2 * a : ℝ) : EReal) := by sorry

end ExPostPrivacy
