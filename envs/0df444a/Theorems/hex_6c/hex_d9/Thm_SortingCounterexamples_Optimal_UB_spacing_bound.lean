-- Prove2me | Theorems.hex_6c.hex_d9.Thm_SortingCounterexamples_Optimal_UB_spacing_bound
-- name    : SortingCounterexamples.Optimal.UB.spacing_bound
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T04:44:22.400069+00:00
-- url     : https://prove2.me/theorems/6cd9bb7b-197b-5bf4-a296-4acebd839e0b
-- title:
--   A uniform spacing on a ranking cell is at most $s$ with probability at most $ns$
-- statement:
--   Let $\sigma$ be a ranking of $n$ items and let $X$ be uniformly distributed on the cell $C_\sigma=\{x\in(0,1)^n: x_{\sigma(0)}<\dots<x_{\sigma(n-1)}\}$. For two consecutive positions $a$ and $b=a+1$ and every $s\ge0$,
--   $$\Pr\bigl[X_{\sigma(b)}-X_{\sigma(a)}\le s\bigr]\ \le\ n s .$$
--
--   After relabelling the coordinates, $X$ is the vector of order statistics of $n$ independent uniform variables, and $X_{\sigma(b)}-X_{\sigma(a)}$ is one of its spacings; this is inequality (5) of the source, $\Pr(G\le s)=1-(1-s)^n\le ns$, used in the truthful case of Lemma 4.4.
--
--   **Formalization Note** This is an auxiliary lemma of the mission's decomposition, stated in the mission's own definitions (`Def_SortingCounterexamples_Optimal_Protocol`, `Def_SortingCounterexamples_Optimal_WeightedUpdate`).
-- source:
--   N. Alon, S. Moran, S. Moran, Sorting from Counterexamples, STOC 2027 submission #549, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/549.pdf, Section 4.1, proof of Lemma 4.4, inequality (5) (Pyke 1965, spacings)

import Mathlib
import Definitions.hex_7d.hex_9c.Def_SortingCounterexamples_Optimal_WeightedUpdate

open MeasureTheory

namespace SortingCounterexamples.Optimal

/-- For `X` uniform on the cell `C_σ` and consecutive positions `a, a+1`, the spacing
`X_{σ(a+1)} - X_{σ(a)}` is at most `s` with probability at most `n s`. -/
theorem UB.spacing_bound {n : ℕ} (σ : Ranking n) (a b : Fin n) (hab : a.val + 1 = b.val)
    (s : ℝ) (hs : 0 ≤ s) :
    cellUniform σ {x | x (σ b) - x (σ a) ≤ s} ≤ ENNReal.ofReal (n * s) := by sorry

end SortingCounterexamples.Optimal
