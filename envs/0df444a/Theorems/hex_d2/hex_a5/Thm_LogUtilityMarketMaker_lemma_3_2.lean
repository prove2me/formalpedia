-- Prove2me | Theorems.hex_d2.hex_a5.Thm_LogUtilityMarketMaker_lemma_3_2
-- name    : LogUtilityMarketMaker.lemma_3_2
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-18T17:30:56.343929+00:00
-- url     : https://prove2.me/theorems/d2a5ff9b-307c-54d2-82b6-a3df8d55eb76
-- title:
--   Lemma 3.2 — Algorithm 2 runs at most $T=\lceil\log_2(1/\varepsilon)\rceil$ iterations
-- statement:
--   Let $C_0>0$, $q_{\max}\ge0$ and $\varepsilon>0$. Whatever estimates $\hat U^t$ Algorithm 2 receives, its while loop executes at most $T=\lceil\log_2(1/\varepsilon)\rceil$ iterations: with rounds numbered from $0$, every executed round $k$ satisfies $k<T$.
--
--   Differences from the source:
--   - generalization: the estimates Û^t produced by Algorithm 3 for a state q → an arbitrary estimate function of the round and the candidate, and any real q_max ≥ 0; reason: the proof uses only the bracket halving; the sampled estimates and the q_max of an integral state are special cases
--   - reading: T = ⌈log₂(1/ε)⌉ (an integer, negative for ε ≥ 2) → the natural-number ceiling ⌈log₂(1/ε)⌉₊ (0 for ε ≥ 1); reason: T counts iterations; for ε ≥ 1 no iteration runs since b¹/a¹ ≤ 2 < e^ε
--   - encoding: at most T iterations of the while loop → every executed round k (numbered from 0) satisfies k < T; reason: executed rounds form an initial segment, so the two statements are equivalent
-- source:
--   Papireddygari, Wang, Waggoner and Pennock, Efficiency of Constant Log Utility Market Makers, arXiv:2510.12952v1, Lemma 3.2, PDF p. 5

import Mathlib
import Definitions.hex_50.hex_ef.Def_LogUtilityMarketMaker_BinarySearch

namespace LogUtilityMarketMaker

/-- arXiv:2510.12952v1, Lemma 3.2 (PDF p. 5): Algorithm 2 executes at most
`T = ⌈log₂(1/ε)⌉` iterations of its while loop, whatever the estimates `Û^t` are. Rounds are
numbered from `0`, so "every executed round `k` satisfies `k < T`" says that at most `T` rounds
run. -/
theorem lemma_3_2 (C0 : ℝ) (hC0 : 0 < C0) (qmax : ℝ) (hqmax : 0 ≤ qmax) (ε : ℝ) (hε : 0 < ε)
    (uhat : ℕ → ℝ → ℝ) :
    ∀ k : ℕ, RoundExecuted C0 ε qmax uhat k → k < roundsT ε := by sorry

end LogUtilityMarketMaker
