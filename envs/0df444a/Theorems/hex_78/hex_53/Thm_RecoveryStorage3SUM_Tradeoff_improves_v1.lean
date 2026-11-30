-- Prove2me | Theorems.hex_78.hex_53.Thm_RecoveryStorage3SUM_Tradeoff_improves_v1
-- name    : RecoveryStorage3SUM.Tradeoff.improves_v1
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T18:15:23.963913+00:00
-- url     : https://prove2.me/theorems/78535dda-1a6f-5c47-8ae9-41954d728c67
-- title:
--   Footnote 1: $n^{2-\varepsilon}$ beats the earlier $n^{11/6-\varepsilon/3}$ for $\varepsilon>1/4$
-- statement:
--   Improvement over the previous version of the paper (footnote on p.1).
--
--   A previous version of the paper (arXiv:2608.22355v1) achieved space $\widetilde O\bigl(n^{\max(2-\varepsilon,\,11/6-\varepsilon/3)}\bigr)$; the current version achieves $\widetilde O(n^{2-\varepsilon})$ by eliminating the explicit storage of heavy values. The two bounds differ exactly when $11/6-\varepsilon/3>2-\varepsilon$, i.e. when $\varepsilon>1/4$. For every $\varepsilon>1/4$ and every $e\in\mathbb N$,
--
--   $$\lim_{n\to\infty}\frac{n^{2-\varepsilon}\log^e n}{n^{11/6-\varepsilon/3}}=0,$$
--
--   so the new space bound is polynomially smaller, even after losing any polylogarithmic factor.
--
--   **Formalization Note** The limit is taken over real $n\to\infty$ with real powers.
-- source:
--   Recovery Beats Storage: Improved Space for Preprocessed 3SUM, footnote * on p.1 (previous version arXiv:2608.22355v1 space bound)

import Mathlib

namespace RecoveryStorage3SUM.Tradeoff

open Filter Topology

/-- Footnote on p.1: the previous version achieved space `Õ(n^{max(2-ε, 11/6-ε/3)})`; for every
`ε > 1/4` the new bound `Õ(n^{2-ε})` is polynomially smaller than `n^{11/6-ε/3}`, even after losing
any polylogarithmic factor: `n^{2-ε} log^e n / n^{11/6-ε/3} → 0`. -/
theorem improves_v1 (ε : ℝ) (hε : 1 / 4 < ε) (e : ℕ) :
    Tendsto (fun n : ℝ => n ^ (2 - ε) * Real.log n ^ e / n ^ (11 / 6 - ε / 3)) atTop (𝓝 0) := by sorry

end RecoveryStorage3SUM.Tradeoff
