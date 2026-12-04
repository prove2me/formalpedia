-- Prove2me | Theorems.hex_a0.hex_9e.Thm_PIRLB_compress
-- name    : PIRLB.compress
-- status  : Proved
-- author  : @axhoover
-- created : 2026-11-30T14:53:06.249396+00:00
-- url     : https://prove2.me/theorems/a09e8076-1b30-50a0-9c77-e3675d26f0d3
-- title:
--   PIR to dual PIR compression
-- statement:
--   Let $\Pi$ be a scheme with parameters $(n,k,s)$ and an oracle-free encoding. Suppose its server view fits in $t$ bits, the server makes at most $q$ oracle queries online, $\Pi$ is $\varepsilon$-correct, and $\Pi$ is $\delta$-private against adversaries making at most $q$ oracle queries. Then there is an $(n,k,t,3s)$-dual PIR whose success probability satisfies
--
--   $$
--   \Pr[R = D[Q]] \;\ge\; \begin{cases} \varepsilon - 2\delta - 2^{1-s} - 2^{1-n} & s \ge 1, \\ \varepsilon - 2\delta - 2^{2-n} & s = 0. \end{cases}
--   $$
--
--   This is the core reduction of the lower bounds. With $s = 0$ it is the statement for public-key and unkeyed DEPIR. Because the view bound is per oracle, it also covers communication-determined schemes, whose view is determined by the oracle and the transcript. Because the adversary budget equals the server's own query count, it also applies to weak PIR.

import Definitions.hex_f3.hex_64.Def_PIRLB
open Filter Topology

namespace PIRLB

theorem compress {n k s : ℕ} (hn : 0 < n) (P : Scheme n k s) (t q : ℕ) (ε δ : ℝ)
    (hfree : P.OracleFree) (hview : P.ViewBits t) (hq : P.SrvQueries q)
    (hcor : P.Correct ε) (hpriv : P.Private δ q) :
    ∃ T : DualPIR n k t (3 * s),
      ε - 2 * δ - (if s = 0 then (2 : ℝ) ^ (2 - (n : ℤ))
        else (2 : ℝ) ^ (1 - (s : ℤ)) + (2 : ℝ) ^ (1 - (n : ℤ))) ≤ T.success := by
  sorry

end PIRLB
