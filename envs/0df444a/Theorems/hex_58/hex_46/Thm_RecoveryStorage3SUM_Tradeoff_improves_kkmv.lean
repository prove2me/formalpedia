-- Prove2me | Theorems.hex_58.hex_46.Thm_RecoveryStorage3SUM_Tradeoff_improves_kkmv
-- name    : RecoveryStorage3SUM.Tradeoff.improves_kkmv
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T14:05:19.853292+00:00
-- url     : https://prove2.me/theorems/5846327f-195c-5b4a-9218-4c4c528e8a19
-- title:
--   $n^{2-\varepsilon}$ space strictly improves on $n^{2-2\varepsilon/3}$
-- statement:
--   Section 1, comparison with prior work.
--
--   For every fixed $\varepsilon>0$ and every exponent $e\in\mathbb N$,
--   $$\lim_{n\to\infty}\frac{n^{2-\varepsilon}\log^e n}{n^{2-2\varepsilon/3}}=0.$$
--
--   So the space bound $\widetilde O(n^{2-\varepsilon})$ of Theorem 1.1 strictly improves, for every fixed $\varepsilon\in(0,1/2]$, on the best prior bound $\widetilde O(n^{2-2\varepsilon/3})$ of Kirkpatrick, Kuszmaul, Mathialagan and Vassilevska Williams. The improvement survives any polylogarithmic loss.
-- source:
--   Carmel, Kosoburd, Krauthgamer, Recovery Beats Storage: Improved Space for Preprocessed 3SUM, STOC 2027 submission #561, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/561.pdf, §1 (after Theorem 1.1), p.2

import Mathlib

set_option autoImplicit false

namespace RecoveryStorage3SUM.Tradeoff

open Filter Topology

/-- Section 1, p.2: for every fixed `ε > 0` the space bound `Õ(n^{2-ε})` strictly improves on the
prior bound `Õ(n^{2-2ε/3})` of [KKMV26], even after losing any polylogarithmic factor:
`n^{2-ε} log^e n / n^{2-2ε/3} → 0`. -/
theorem improves_kkmv (ε : ℝ) (hε : 0 < ε) (e : ℕ) :
    Tendsto (fun n : ℝ => n ^ (2 - ε) * Real.log n ^ e / n ^ (2 - 2 * ε / 3)) atTop (𝓝 0) := by sorry

end RecoveryStorage3SUM.Tradeoff
