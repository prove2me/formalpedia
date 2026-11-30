-- Prove2me | Theorems.hex_73.hex_2b.Thm_RecoveryStorage3SUM_Tradeoff_Lp_bound
-- name    : RecoveryStorage3SUM.Tradeoff.Lp_bound
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T13:03:20.744738+00:00
-- url     : https://prove2.me/theorems/732b764d-eaa9-5c40-8e15-2aa092374408
-- title:
--   $Lp=\widetilde O(n^2)$
-- statement:
--   Sections 3 and 5.1.
--
--   Let $n>1$ and let $\delta$ be real. Each partition has $L=6n^{\delta}\log^2 n$ parts, and the prime of a run satisfies $p<2n^{2-\delta}\log^3 n$. Then
--   $$L\,p<12\,n^2\log^5 n.$$
--
--   This is the bound $Lp=\widetilde O(n^2)$ used in the space analysis of Section 5.1.
-- source:
--   Carmel, Kosoburd, Krauthgamer, Recovery Beats Storage: Improved Space for Preprocessed 3SUM, STOC 2027 submission #561, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/561.pdf, §3 (parameters) and §5.1, p.14

import Mathlib

set_option autoImplicit false

namespace RecoveryStorage3SUM.Tradeoff

/-- Sections 3 and 5.1: with `L = 6 n^δ log² n` parts and a prime `p < 2 n^{2-δ} log³ n`,
`L p < 12 n² log⁵ n`, i.e. `L p = Õ(n²)`. -/
theorem Lp_bound (n δ p : ℝ) (hn : 1 < n) (hp : p < 2 * n ^ (2 - δ) * Real.log n ^ 3) :
    6 * n ^ δ * Real.log n ^ 2 * p < 12 * n ^ (2 : ℝ) * Real.log n ^ 5 := by sorry

end RecoveryStorage3SUM.Tradeoff
