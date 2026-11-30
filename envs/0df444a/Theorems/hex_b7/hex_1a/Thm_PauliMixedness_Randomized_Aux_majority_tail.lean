-- Prove2me | Theorems.hex_b7.hex_1a.Thm_PauliMixedness_Randomized_Aux_majority_tail
-- name    : PauliMixedness.Randomized.Aux.majority_tail
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T20:53:42.025675+00:00
-- url     : https://prove2.me/theorems/b71aa059-06d9-57f4-8052-45d531b8eeed
-- title:
--   Majority amplification with $2\lceil 8\ln(1/\delta)\rceil+1$ trials
-- statement:
--   Let $0<\delta<1/2$ and $R=2\lceil 8\ln(1/\delta)\rceil+1$. Consider $R$ independent Bernoulli trials, each succeeding with probability $q\in[0,1]$. Then
--
--   1. if $q\le1/4$, a strict majority of successes occurs with probability at most $\delta$;
--   2. if $q\ge3/4$, a strict majority of successes occurs with probability at least $1-\delta$.
--
--   This is the black-box amplification used for Algorithm 2 and Algorithm 1.
-- source:
--   Dharmavarapu, Acharya, Yu, Liu, Near-Optimal Mixedness Testing with Pauli Measurements, STOC 2027 submission #231, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/231.pdf, amplification step, p.26 and p.17

import Definitions.hex_59.hex_ab.Def_PauliMixedness_Randomized_KrawtCheck

namespace PauliMixedness.Randomized.Aux

/-- Black-box amplification (p.26): with R = 2⌈8 ln(1/δ)⌉+1 independent trials,
each succeeding with probability q, a strict majority of successes occurs with
probability at most δ if q ≤ 1/4 and at least 1-δ if q ≥ 3/4. -/
theorem majority_tail (δ : ℝ) (hδ0 : 0 < δ) (hδ : δ < 1 / 2) (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    (q ≤ 1 / 4 →
      ∑ c : Fin (krawtRepetitions δ) → Bool, (∏ r, if c r then q else 1 - q) *
        (if krawtRepetitions δ < 2 * (Finset.univ.filter (fun r => c r = true)).card
          then (1 : ℝ) else 0) ≤ δ) ∧
    (3 / 4 ≤ q →
      1 - δ ≤ ∑ c : Fin (krawtRepetitions δ) → Bool, (∏ r, if c r then q else 1 - q) *
        (if krawtRepetitions δ < 2 * (Finset.univ.filter (fun r => c r = true)).card
          then (1 : ℝ) else 0)) := by sorry

end PauliMixedness.Randomized.Aux
