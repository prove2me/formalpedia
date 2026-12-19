-- Prove2me | Theorems.hex_4f.hex_4e.Thm_ChoresWMMS_per_chore_tail_identities
-- name    : ChoresWMMS.per_chore_tail_identities
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T06:11:28.869007+00:00
-- url     : https://prove2.me/theorems/4f4ea20b-60b3-5b56-a4ea-3495d0bb7f0b
-- title:
--   Per-chore tail identities $\int_x^y\mathbf 1\{p>z\}dz=(p-x)^+-(p-y)^+$ (Lemma 4.5)
-- statement:
--   Per-chore identities behind the upper-tail calculus (proof of Lemma 4.5).
--
--   Fix the price $p=p_h$ of a single chore $h$ and write $x^+=\max\{x,0\}$.
--
--   1. For all real $x,y$, with oriented integration when $x>y$,
--   $$
--   \int_x^y \mathbf 1\{p>z\}\,dz=(p-x)^+-(p-y)^+ .
--   $$
--   2. For reals $b<c$ with $p>b$,
--   $$
--   \min\{p,c\}=(p-b)^+-(p-c)^+ + b .
--   $$
--
--   Summing the first identity over the finitely many chores gives the tail identity $E(x)-E(y)=\int_x^y D(z)\,dz$ (equation (7)), where $D(z)=|\{h:p_h>z\}|$ and $E(z)=\sum_h(p_h-z)^+$. Summing the second over the chores with $p_h>b$ gives equation (8), $\sum_{h:p_h>b}\min\{p_h,c\}=E(b)-E(c)+bD(b)$, which converts capped prices into upper-tail functions in Lemma 4.7.
--
--   **Formalization Note** The indicator $\mathbf 1\{p>z\}$ is written `if z < p then 1 else 0`, and the integral is Mathlib's oriented interval integral `∫ z in x..y`.
-- source:
--   Nguyen, Elbassioni, Rothe (arXiv:2610.15520), proof of Lemma 4.5, p. 8: 'For a fixed chore h, the indicator 1{p_h>z} is equal to 1 on [0, p_h) and 0 beyond p_h. Hence ∫_x^y 1{p_h>z} dz = (p_h − x)+ − (p_h − y)+. ... If p_h ≤ c, then (p_h − b)+ − (p_h − c)+ + b = p_h. If p_h > c, then the same expression equals c. Thus in either case min{p_h, c} = (p_h − b)+ − (p_h − c)+ + b.'

import Mathlib

namespace ChoresWMMS

theorem per_chore_tail_identities (p : ℝ) :
    (∀ x y : ℝ, (∫ z in x..y, (if z < p then (1 : ℝ) else 0)) = max (p - x) 0 - max (p - y) 0) ∧
    (∀ b c : ℝ, b < c → b < p → min p c = max (p - b) 0 - max (p - c) 0 + b) := by sorry

end ChoresWMMS
