-- Prove2me | Theorems.hex_64.hex_6d.Thm_ChoresWMMS_e_lb_geometric_capacity
-- name    : ChoresWMMS.e_lb_geometric_capacity
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T22:35:14.33902+00:00
-- url     : https://prove2.me/theorems/646dba69-b0fd-54fb-92a6-17e4fdace6e7
-- title:
--   Geometric capacity inequality $q(\ell+3)\le t\,g^{\ell}$, $g=1+\frac1t$, $q=g^{t-3}$
-- statement:
--   This is Lemma 5.3 (geometric capacity inequality) of Nguyen, Elbassioni and Rothe. It is the first ingredient of their construction showing that no universal WMMS approximation factor below $e$ is possible for chores, which strengthens the lower bound $2$ of Theorem 4 of the mission paper.
--
--   Fix an integer $t\ge4$ and put
--   $$
--   g=1+\frac1t,\qquad q=g^{\,t-3}.
--   $$
--   Then for every integer $\ell\ge0$,
--   $$
--   q\,(\ell+3)\ \le\ t\,g^{\ell}.
--   $$
--
--   In the lower-bound instance the agent groups have total weights $W_j=g^{\,j-2}$, so the capacity available before block $j$ grows like $t\,g^{\ell}$. The inequality says this capacity always exceeds $q$ times the number of blocks to be packed. The sequence $t\,g^\ell/(\ell+3)$ is minimized at $\ell=t-3$ and $\ell=t-2$, where it equals $q$. The case $\ell=0$ gives $q\le t/3$.
--
--   **Formalization Note** $t$ is a natural number cast to $\mathbb R$, and $t-3$ is natural-number subtraction, which is harmless since $t\ge4$.
-- source:
--   Nguyen, Elbassioni, Rothe, 'Improving the Bounds on Approximating Weighted Maximin Share for Chores', Section 5.2, Lemma 5.3 (Geometric capacity inequality), eq. (27), p. 12. Strengthens the lower bound of arXiv:2510.06581v2, Theorem 4 (p. 15).

import Mathlib

namespace ChoresWMMS

theorem e_lb_geometric_capacity (t : ℕ) (ht : 4 ≤ t) (ℓ : ℕ) :
    ((1 + 1 / (t : ℝ)) ^ (t - 3)) * ((ℓ : ℝ) + 3) ≤ (t : ℝ) * (1 + 1 / (t : ℝ)) ^ ℓ := by sorry

end ChoresWMMS
