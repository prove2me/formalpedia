-- Prove2me | Theorems.hex_9f.hex_c0.Thm_ExplainInfoDesign_theorem_3_1_lower
-- name    : ExplainInfoDesign.theorem_3_1_lower
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T05:32:52.922127+00:00
-- url     : https://prove2.me/theorems/9fc0cca6-d870-53ea-a031-450a4dad8287
-- title:
--   $\mathrm{OPT}_{\mathcal I}(K)\le 2\,\mathrm{OPT}^{\mathrm{part}}_{\mathcal I}(K)$ on $[0,1]$
-- statement:
--   Let $F$ be a continuous prior on $[0,1]$ (absolutely continuous with full support), $u:[0,1]\to[0,1]$ upper semicontinuous and $K\ge2$. Then
--   $$\mathrm{OPT}_{\mathcal I}(K)\le 2\,\mathrm{OPT}^{\mathrm{part}}_{\mathcal I}(K),$$
--   i.e. $\mathrm{PoE}(\mathcal I,K)\ge 1/2$.
-- source:
--   Chen, Lin, Tang, Tucker-Foltz, Explainable Information Design, arXiv:2508.14196v4, https://arxiv.org/abs/2508.14196v4, Theorem 3.1, lower-bound part (p. 11; proof via bi-pooling and Algorithm 1, Lemma 5.2)

import Mathlib
import Definitions.hex_22.hex_66.Def_ExplainInfoDesign_IntervalPartitional
open MeasureTheory Set

namespace ExplainInfoDesign

theorem theorem_3_1_lower (F : Measure ℝ) (u : ℝ → ℝ) (hF : IsContinuousPrior stateInterval F)
    (hu : IsUtility stateInterval u) (K : ℕ) (hK : 2 ≤ K) : OPT F u K ≤ 2 * OPTpart F u K := by sorry

end ExplainInfoDesign
