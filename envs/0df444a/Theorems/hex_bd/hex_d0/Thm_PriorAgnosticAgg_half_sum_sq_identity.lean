-- Prove2me | Theorems.hex_bd.hex_d0.Thm_PriorAgnosticAgg_half_sum_sq_identity
-- name    : PriorAgnosticAgg.half_sum_sq_identity
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T11:35:54.361488+00:00
-- url     : https://prove2.me/theorems/bdd05a50-583a-58fb-92d5-8c1bb9ca3802
-- title:
--   $\frac12((c-a)^2+(c-b)^2)=(c-\frac{a+b}2)^2+\frac{(a-b)^2}4\ge\frac{(a-b)^2}4$
-- statement:
--   For all real numbers $a,b,c$,
--   $$\frac12\Big((c-a)^2+(c-b)^2\Big)=\Big(c-\frac{a+b}{2}\Big)^2+\frac{(a-b)^2}{4}\ \ge\ \frac{(a-b)^2}{4}.$$
--
--   This is the inequality used in the proof of the Theorem 5.1 lower bound. When two information structures produce the same report profile with equal probability but different omniscient forecasts $a$ and $b$, any aggregator must output a single value $c$ on that profile. Its average squared error over the two structures is then at least $(a-b)^2/4$, whatever $c$ is.
-- source:
--   arXiv:2604.24517v2, proof of Theorem 5.1, final inequality, p. 22

import Mathlib

namespace PriorAgnosticAgg
theorem half_sum_sq_identity (a b c : ℝ) :
    (1 / 2 * ((c - a) ^ 2 + (c - b) ^ 2) = (c - (a + b) / 2) ^ 2 + (a - b) ^ 2 / 4) ∧
    (a - b) ^ 2 / 4 ≤ 1 / 2 * ((c - a) ^ 2 + (c - b) ^ 2) := by sorry
end PriorAgnosticAgg
