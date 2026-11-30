-- Prove2me | Theorems.hex_ac.hex_9b.Thm_RecoveryStorage3SUM_Tradeoff_space_exponent_final
-- name    : RecoveryStorage3SUM.Tradeoff.space_exponent_final
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T18:03:46.113521+00:00
-- url     : https://prove2.me/theorems/ac9be3c9-fd60-5d2d-8667-a007339e9d89
-- title:
--   Section 5.1: $n+n^{2-t/2}\le 2n^{2-\epsilon}$ for $t=2\epsilon$
-- statement:
--   The final space bound, from Section 5.1, p.14: 'The total space complexity is $\tilde O(n+n^{2-t/2})$', and with $t=2\epsilon$ 'the space is $\tilde O(n^{2-\epsilon})$'.
--
--   Let $n\ge1$ and $\varepsilon\le1$. Then, with $t=2\varepsilon$,
--
--   $$n+n^{2-t/2}=n+n^{2-2\varepsilon/2}\le2\,n^{2-\varepsilon}.$$
--
--   The term $n$ accounts for the sets $A$, $B$, $R$ and the primes and partitions of the runs, and $n^{2-t/2}$ for the FN structures. Since $2-\varepsilon\ge1$, the linear term is absorbed. So for every $\varepsilon\in[0,\frac12]$ the space is $\tilde O(n^{2-\varepsilon})$, as stated in Theorem 1.1.
-- source:
--   Recovery Beats Storage: Improved Space for Preprocessed 3SUM, Section 5.1 ('The total space complexity is O~(n + n^{2-t/2})' and 'Set delta = 1/2 - eps and t = 2 eps. Then the query time is O~(n^{3/2+eps}) and the space is O~(n^{2-eps})'), p.14; Theorem 1.1, p.2

import Mathlib

namespace RecoveryStorage3SUM.Tradeoff

/-- Section 5.1, p.14 ("The total space complexity is `Õ(n + n^{2-t/2})`" and "Set ... `t = 2ε`.
Then ... the space is `Õ(n^{2-ε})`"): for `n ≥ 1` and `ε ≤ 1`, with `t = 2ε`,
`n + n^{2 - t/2} ≤ 2 n^{2-ε}`; the linear term is absorbed. -/
theorem space_exponent_final (n ε : ℝ) (hn : 1 ≤ n) (hε : ε ≤ 1) :
    n + n ^ (2 - 2 * ε / 2) ≤ 2 * n ^ (2 - ε) := by sorry

end RecoveryStorage3SUM.Tradeoff
