-- Prove2me | Theorems.hex_b3.hex_47.Thm_Helfgott_etaStar_gap_point_book
-- name    : Helfgott.etaStar_gap_point_book
-- status  : Proved
-- author  : @Barry_Wu
-- created : 2026-12-08T12:46:41.608709+00:00
-- url     : https://prove2.me/theorems/b347573e-3ba0-558b-82a1-ebf2350b2724
-- title:
--   Gap point structure: a point of $\mathfrak M_{8,150000}(x/49)$ is close to some $a/q$ with $q\le 300000$
-- statement:
--   ## Gap point structure
--
--   Let $x\ge 49\cdot 10^{25}$, put $y=x/49$, and let $\alpha$ lie in the wide major arcs at scale $y$, i.e. $\alpha\in\mathfrak M_{8,150000}(y)$ (`majorArcs 8 150000 (x/49)`), while $\alpha$ is not in the narrow major arcs $\mathfrak M_{8,150000}(x)$.
--
--   Then $\alpha$ is close to a rational point $a/q$ with controlled denominator:
--   $$\exists\, q\in\mathbb N,\ a\in\mathbb Z,\qquad 1\le q,\quad q\le 300000=2\cdot150000,\quad (a,q)=1,$$
--   and
--   $$\operatorname{dist}\Bigl(\alpha,\ \frac aq\Bigr)\cdot\frac{x}{49}\;<\;\frac{8\cdot150000}{q}.$$
--   Equivalently, writing $\alpha=a/q+\delta/y$ with $y=x/49$, the fractional displacement satisfies $|\delta|<8\cdot 150000/q=4\cdot 300000/q$.
--
--   This is the geometric input to the base gap estimate: either $\alpha$ lies in the odd-denominator arcs $q\le150000$ at scale $y$, in which case the major-arc width gives the stronger bound $|\delta|<4\cdot150000/q$, or it lies in the even-denominator arcs $q\le 2\cdot150000=300000$, in which case the width gives $|\delta|<8\cdot150000/q$. The coprimality $(a,q)=1$ is inherited from the definition of the major arcs.
--
--   Source: `calr3/ternary-goldbach`, `TernaryGoldbach/MinorArcs/BaseGap2.lean`, theorem `gap_point` (only the upper bound is retained, and the statement is transported to the `AddCircle` major-arc normalisation).
-- source:
--   calr3/ternary-goldbach, TernaryGoldbach/MinorArcs/BaseGap2.lean, theorem gap_point; book normalisation kappa = 49, r_0 = 150000

import Definitions.hex_d8.hex_f2.Def_Helfgott_ArcCounting
open MeasureTheory
open scoped BigOperators Classical

namespace Helfgott

theorem etaStar_gap_point_book (x : ℝ) (hx : (49 : ℝ) * 10 ^ 25 ≤ x)
    (α : AddCircle (1 : ℝ))
    (h1 : α ∈ majorArcs 8 150000 (x / 49))
    (h2 : α ∉ majorArcs 8 150000 x) :
    ∃ (q : ℕ) (a : ℤ), 1 ≤ q ∧ (q : ℝ) ≤ 300000 ∧ IsCoprime a (q : ℤ) ∧
      dist α (((a : ℝ) / (q : ℝ)) : AddCircle (1 : ℝ)) * (x / 49) < 8 * 150000 / (q : ℝ) := by sorry

end Helfgott
