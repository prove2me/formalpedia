-- Prove2me | Theorems.hex_7f.hex_55.Thm_LogUtilityMarketMaker_theorem_3_4
-- name    : LogUtilityMarketMaker.theorem_3_4
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-18T17:30:58.912702+00:00
-- url     : https://prove2.me/theorems/7f55115c-d0cb-5381-a30e-383483928635
-- title:
--   Theorem 3.4 (corrected: output is $\hat C^t$ on break, else the final bracket's midpoint) — w.p. $\ge1-\delta$, $C(q)/(1+2\varepsilon)\le\hat C\le C(q)(1+2\varepsilon)$
-- statement:
--   For every $N\ge1$, initial cost $C_0>0$, integral state $q:\{0,\dots,N-1\}\to\mathbb N$, $\varepsilon>0$ and $\delta>0$: with probability at least $1-\delta$ over Algorithm 3's samples, the output $\hat C$ of Algorithm 2 satisfies
--   $$\frac{C(q)}{1+2\varepsilon}\le\hat C\le C(q)(1+2\varepsilon),$$
--   where $C(q)$ is the CLUM cost, the solution of Equation (1).
--
--   Differences from the source:
--   - correction: Algorithm 2 line 19 'Return Ĉ^t', after 't = t + 1', i.e. a midpoint never computed → the output is the current Ĉ^t after a Break and the midpoint (a + b)/2 of the final bracket when the while condition fails; reason: the proof of Theorem 3.4 uses Ĉ^T = (a^T + b^T)/2 on a normal exit and Ĉ^T at the Break; for q_max = 0 the loop never runs and the printed return is undefined
--   - reading: estimate Ĉ^T of C(q), T the round count → the algorithm's output, whatever the number of executed rounds; reason: T only names the final round; by Lemma 3.2 the loop has exited within ⌈log₂(1/ε)⌉₊ rounds
--   - reading: m = T·L²·log(2/δ)/(2ε²) samples and T = ⌈log₂(1/ε)⌉ → ⌈m⌉ samples (none when {j : q_j < q_max} is empty, Û₂ := 0 when nothing is drawn) and the natural-number ceiling for T; reason: as in Lemma 3.3
--   - reading: Algorithm 3 line 6, Sample m X_i s i.i.d. as long as X_i ≠ log(Ĉ − q_max) → each draw is an index uniform on {j : q_j < q_max}, the draws i.i.d.; reason: X_i = log(Ĉ − q_max) exactly when q_i = q_max, so rejection sampling from the uniform law on outcomes gives the uniform law on {j : q_j < q_max}; with the factor (N − s_qmax)/N the estimate Û₂ is unbiased for U₂
--   - encoding: probability over i.i.d. uniform samples, independent across rounds → the fraction of sample arrays (round, draw) ↦ index in {j : q_j < q_max} lying in the event; reason: the uniform distribution on the finite array is the product of the uniform laws of the draws
-- source:
--   Papireddygari, Wang, Waggoner and Pennock, Efficiency of Constant Log Utility Market Makers, arXiv:2510.12952v1, Theorem 3.4, PDF p. 6

import Mathlib
import Definitions.hex_50.hex_ef.Def_LogUtilityMarketMaker_BinarySearch

namespace LogUtilityMarketMaker

/-- arXiv:2510.12952v1, Theorem 3.4 (PDF p. 6): for every `C₀ > 0`, integral state
`q : Fin N → ℕ` (`N ≥ 1`), `ε > 0` and `δ > 0`, with probability at least `1 − δ` over Algorithm 3's
samples the output `Ĉ` of Algorithm 2 satisfies `C(q)/(1 + 2ε) ≤ Ĉ ≤ C(q)(1 + 2ε)`. -/
theorem theorem_3_4 (N : ℕ) (hN : 1 ≤ N) (C0 : ℝ) (hC0 : 0 < C0) (q : Fin N → ℕ) (ε δ : ℝ)
    (hε : 0 < ε) (hδ : 0 < δ) :
    1 - δ ≤ sampleProb C0 ε δ q (fun ω =>
      cost C0 (realState q) / (1 + 2 * ε) ≤ randomOutput C0 ε δ q ω ∧
      randomOutput C0 ε δ q ω ≤ cost C0 (realState q) * (1 + 2 * ε)) := by sorry

end LogUtilityMarketMaker
