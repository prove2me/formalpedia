-- Prove2me | Theorems.hex_c2.hex_d8.Thm_FixedEntropy20261210_deterministic_two_scales
-- name    : FixedEntropy20261210.deterministic_two_scales
-- status  : Open
-- author  : @Somehow
-- created : 2026-12-10T10:33:57.270365+00:00
-- url     : https://prove2.me/theorems/c2d803bb-34bd-5915-8c9a-61453c34950b
-- title:
--   Exact deterministic rates at quadratic and cubic dimensions under fixed negative entropy
-- statement:
--   On the $d$-coordinate simplex, consider convex objectives $L$-smooth relative to fixed negative entropy. Each of $T$ queries can be an arbitrary adaptive exact value and tangent-gradient query in the relative interior, and the output can lie on the closed simplex.
--
--   For any fixed $0<a\le b<\infty$, as $T$ grows the deterministic minimax error has the following tight orders:
--   $$
--   \begin{aligned}
--   \Theta_{a,b}(L/T) &\qquad aT^2\le d\le bT^2,\\
--   \Theta_{a,b}(L\log T/T) &\qquad aT^3\le d\le bT^3 .
--   \end{aligned}
--   $$
--   The same oracle model is used at both scales. At the quadratic scale a new upper bound meets the coordinate lower bound. At the cubic scale the logarithmic lower bound meets the mirror-descent upper bound. These two regimes locate opposite outcomes for the logarithmic gap in Aguirre–Ostrovskii's Remark R1.
--
--   ### Query budget for a target error
--
--   Write $n=L/\varepsilon$. If $d\asymp n^2$, the least deterministic budget for worst-case error at most $\varepsilon$ is $\Theta(n)$. The dimension-dependent upper bound gives a budget of order $n$ with a large constant. At a sufficiently small constant times $n$, the quadratic-coordinate lower bound exceeds $\varepsilon$.
--
--   If $d\asymp(n\log n)^3$, the least budget is $\Theta(n\log n)$. The mirror-descent upper bound uses $\log d=O(\log n)$. At a small constant times $n\log n$, the polynomial-dimensional logarithmic lower bound applies and exceeds $\varepsilon$. Unused calls may be padded, so those lower bounds also rule out smaller budgets.
-- source:
--   Sharp first-order query bounds for fixed negative-entropy relative smoothness, v2 (10 December 2026). Contribution 1. Proof notes dated 9 December 2026, serial-query notes Sections 1–5 and cubic-dimensional notes Sections 2, 8 and 9. Literature connection: https://arxiv.org/html/2607.27476v1#S1.

import Definitions.hex_31.hex_d0.Def_FixedEntropy20261210_Oracle

open FixedEntropy20261210

theorem FixedEntropy20261210.deterministic_two_scales :
    TightAtScale 2 (fun T L => L / T) ∧
      TightAtScale 3 (fun T L => L * Real.log (T : ℝ) / T) := by sorry
