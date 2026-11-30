-- Prove2me | Theorems.hex_79.hex_36.Thm_RecoveryStorage3SUM_Tradeoff_recover_time
-- name    : RecoveryStorage3SUM.Tradeoff.recover_time
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T13:20:14.005936+00:00
-- url     : https://prove2.me/theorems/7936e0f7-dde7-58fb-a744-d396e012e03e
-- title:
--   Total cost of the Recover calls: $\widetilde O(n^{1+\delta+t})$
-- statement:
--   Section 5.1, query time complexity.
--
--   Let $n\ge3$, $t\ge0$, and $c_J,c_K,q\ge0$. A query has at most $qn$ targets. Each target executes $\mathrm{Recover}$ in each of the $J=c_J\log n$ runs. One execution makes $KL$ inverter calls of cost $T=n^t$ each and reads at most $L$ values, where $K=c_K\log n$ and $L=6n^\delta\log^2n$. The total work satisfies
--   $$qn\cdot c_J\log n\cdot\bigl(KLT+L\bigr)\le 6\,q\,c_J(c_K+1)\,n^{1+\delta+t}\log^4 n.$$
--
--   This is the $\widetilde O(n^{1+\delta+t})$ term of the query time. Balanced against the $\widetilde O(n^{2-\delta})$ cost of computing $C^\star$ and the residue counts, it gives the query time $\widetilde O(n^{3/2+\varepsilon})$ of Theorem 1.1.
-- source:
--   Carmel, Kosoburd, Krauthgamer, Recovery Beats Storage: Improved Space for Preprocessed 3SUM, STOC 2027 submission #561, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/561.pdf, §5.1 (query time complexity), p.14

import Mathlib

set_option autoImplicit false

namespace RecoveryStorage3SUM.Tradeoff

/-- Section 5.1, p.14 (query time): `q n` targets each execute `Recover` in `J = c_J log n` runs; one
execution makes `K L` inverter calls of cost `T = n^t` (with `K = c_K log n`, `L = 6 n^δ log² n`)
and reads at most `L` values. The total is at most `6 q c_J (c_K + 1) n^{1+δ+t} log⁴ n`, i.e.
`Õ(n^{1+δ+t})`. -/
theorem recover_time (n δ t cJ cK q : ℝ) (hn : 3 ≤ n) (ht : 0 ≤ t) (hcJ : 0 ≤ cJ) (hcK : 0 ≤ cK)
    (hq : 0 ≤ q) :
    q * n * (cJ * Real.log n) *
        (cK * Real.log n * (6 * n ^ δ * Real.log n ^ 2) * n ^ t + 6 * n ^ δ * Real.log n ^ 2) ≤
      6 * q * cJ * (cK + 1) * n ^ (1 + δ + t) * Real.log n ^ 4 := by sorry

end RecoveryStorage3SUM.Tradeoff
