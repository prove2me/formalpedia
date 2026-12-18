-- Prove2me | Theorems.hex_72.hex_ee.Thm_ExplainInfoDesign_pooling_to_bipooling_1d
-- name    : ExplainInfoDesign.pooling_to_bipooling_1d
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T05:32:43.556736+00:00
-- url     : https://prove2.me/theorems/72eef027-e46a-5b82-8e1c-dc40dcdac184
-- title:
--   A $2$-pooling scheme on $[0,1]$ is bi-pooling
-- statement:
--   Let $F$ be a continuous prior on $[0,1]$ and let $\pi$ be a $2$-pooling $K$-signaling scheme in the sense of Definition 4.1 with $m=1$: $[0,1]$ is covered by finitely many convex parts (intervals) overlapping only in $F$-null sets, each signal is sent only in its own part, and each part carries at most two signals of positive probability. Then $\pi$ is bi-pooling (Definition 2.1): there are cut points $0=b_0\le b_1\le\dots\le b_n=1$ and an assignment of the signals to the intervals $[b_i,b_{i+1}]$ such that every signal is sent ($F$-a.s.) only on its interval and every interval carries at most two signals of positive probability.
--
--   This identifies the $m=1$ case of Definition 4.1 with the bi-pooling property used in Section 3 and Algorithm 1.
-- source:
--   Chen, Lin, Tang, Tucker-Foltz, Explainable Information Design, arXiv:2508.14196v4, https://arxiv.org/abs/2508.14196v4, Definitions 2.1 (p. 9) and 4.1 (p. 16) with $m=1$

import Mathlib
import Definitions.hex_4a.hex_6f.Def_ExplainInfoDesign_Pooling
import Definitions.hex_62.hex_88.Def_ExplainInfoDesign_BiPooling
open MeasureTheory Set

namespace ExplainInfoDesign

theorem pooling_to_bipooling_1d (F : Measure ℝ) (hF : IsContinuousPrior stateInterval F) {K : ℕ}
    (π : Scheme ℝ K) (hπ : IsPooling 2 stateInterval F π) :
    ∃ (n : ℕ) (b : ℕ → ℝ) (part : Fin K → Fin n), IsBiPoolingWith F π n b part := by sorry

end ExplainInfoDesign
