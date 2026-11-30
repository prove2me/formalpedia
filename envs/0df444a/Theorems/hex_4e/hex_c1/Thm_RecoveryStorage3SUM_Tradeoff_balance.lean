-- Prove2me | Theorems.hex_4e.hex_c1.Thm_RecoveryStorage3SUM_Tradeoff_balance
-- name    : RecoveryStorage3SUM.Tradeoff.balance
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T12:48:45.635077+00:00
-- url     : https://prove2.me/theorems/4ec111b7-6e62-4b65-a2bf-cfdba29cc8b0
-- title:
--   Balancing the tradeoff: $\delta=1/2-\varepsilon$, $t=2\varepsilon$
-- statement:
--   Section 5.1, choice of parameters.
--
--   For real $\varepsilon$ and $n>0$, set $\delta=\tfrac12-\varepsilon$ and $t=2\varepsilon$. Then
--   $$n^{2-\delta}+n^{1+\delta+t}=2\,n^{3/2+\varepsilon},\qquad n^{2-t/2}=n^{2-\varepsilon}.$$
--
--   The query time $\widetilde O(n^{2-\delta}+n^{1+\delta+t})$ thus becomes $\widetilde O(n^{3/2+\varepsilon})$, and the space $\widetilde O(n^{2-t/2})$ becomes $\widetilde O(n^{2-\varepsilon})$. These are the bounds of Theorem 1.1.
-- source:
--   Carmel, Kosoburd, Krauthgamer, Recovery Beats Storage: Improved Space for Preprocessed 3SUM, STOC 2027 submission #561, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/561.pdf, §5.1 (The time-space tradeoff), pp.13-14

import Mathlib

set_option autoImplicit false

namespace RecoveryStorage3SUM.Tradeoff

/-- Section 5.1, p.14: with `δ = 1/2 - ε` and `t = 2ε`, the query time `n^{2-δ} + n^{1+δ+t}` is
`2 n^{3/2+ε}` and the space `n^{2-t/2}` is `n^{2-ε}`. -/
theorem balance (ε n : ℝ) (hn : 0 < n) :
    n ^ (2 - (1 / 2 - ε)) + n ^ (1 + (1 / 2 - ε) + 2 * ε) = 2 * n ^ (3 / 2 + ε) ∧
      n ^ (2 - 2 * ε / 2) = n ^ (2 - ε) := by sorry

end RecoveryStorage3SUM.Tradeoff
