-- Prove2me | Theorems.hex_82.hex_4b.Thm_ExplainInfoDesign_bipooling_unif_two_thirds
-- name    : ExplainInfoDesign.bipooling_unif_two_thirds
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T05:33:02.969568+00:00
-- url     : https://prove2.me/theorems/824b2dbf-1c29-54fb-8172-1682f440d24e
-- title:
--   Uniform prior: a bi-pooling scheme converts to a $K'$-partitional policy keeping $2/3$
-- statement:
--   Let $F=\mathrm{Uniform}[0,1]$ and $u:[0,1]\to[0,1]$ upper semicontinuous. Let $\pi$ be a bi-pooling $K$-signaling scheme (Definition 2.1) with intervals $[b_i,b_{i+1}]$, and let $K'$ satisfy $3K\le 2K'$. Then there is a $K'$-interval-partitional policy $\pi_A$ with
--   $$U(\pi_A)\ge\frac23\,U(\pi).$$
--
--   Each bi-pooling interval with two signals is replaced by three intervals (Lemma 3.1) and each interval with one signal is kept, so at most $3K/2$ intervals are used.
-- source:
--   Chen, Lin, Tang, Tucker-Foltz, Explainable Information Design, arXiv:2508.14196v4, https://arxiv.org/abs/2508.14196v4, proof of Theorem 3.2 (pp. 13-14), applying Lemma 3.1 on every bi-pooling interval

import Mathlib
import Definitions.hex_62.hex_88.Def_ExplainInfoDesign_BiPooling
import Definitions.hex_22.hex_66.Def_ExplainInfoDesign_IntervalPartitional
open MeasureTheory Set

namespace ExplainInfoDesign

theorem bipooling_unif_two_thirds (u : ℝ → ℝ) (hu : IsUtility stateInterval u) {K n : ℕ}
    (π : Scheme ℝ K) (b : ℕ → ℝ) (part : Fin K → Fin n) (hπ : IsBiPoolingWith unifUnit π n b part)
    (K' : ℕ) (hK' : 3 * K ≤ 2 * K') :
    ∃ πA : Scheme ℝ K', IsIntervalPartitional K' πA ∧
      (2 / 3 : ℝ) * expUtil unifUnit u π ≤ expUtil unifUnit u πA := by sorry

end ExplainInfoDesign
