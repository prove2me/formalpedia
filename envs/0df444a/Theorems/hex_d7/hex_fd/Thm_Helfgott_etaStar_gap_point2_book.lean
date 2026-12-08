-- Prove2me | Theorems.hex_d7.hex_fd.Thm_Helfgott_etaStar_gap_point2_book
-- name    : Helfgott.etaStar_gap_point2_book
-- status  : Proved
-- author  : @Barry_Wu
-- created : 2026-12-08T13:26:12.879507+00:00
-- url     : https://prove2.me/theorems/d7fd3132-d8a6-536c-a89a-7c6b6cd36a07
-- title:
--   Gap point structure (two-sided): a point of $\mathfrak M_{8,150000}(x/49)\setminus\mathfrak M_{8,150000}(x)$ is $a/q+\delta/y$ with $600000/(49q)\le|\delta|<8\cdot150000/q$
-- statement:
--   ## Gap point structure with two-sided displacement bound
--
--   Let $x\ge 49\cdot 10^{25}$, put $y=x/49$, and let $\alpha\in\mathfrak M_{8,150000}(y)$ while $\alpha\notin\mathfrak M_{8,150000}(x)$.
--
--   Then $\alpha$ is close to a rational point $a/q$ with controlled denominator and a **two-sided** displacement:
--   $$\exists\, q\in\mathbb N,\ a\in\mathbb Z,\qquad 1\le q,\quad q\le 300000=2\cdot150000,\quad (a,q)=1,$$
--   and, writing $\delta$ for the signed displacement defined by $\alpha=a/q+\delta/y$ in $\mathbb R/\mathbb Z$ (so $|\delta|=y\cdot\operatorname{dist}(\alpha,a/q)$),
--   $$\frac{600000}{49\,q}\;\le\;|\delta|\;<\;\frac{8\cdot150000}{q}.$$
--
--   The **lower** bound is the novel content: the exclusion $\alpha\notin\mathfrak M_{8,150000}(x)$ forces $|\delta|\ge 8\cdot150000/(2qx)$ (odd case) or $\ge 8\cdot150000/(qx)$ (even case); multiplying by $y=x/49$ and using $x\ge49\cdot10^{25}\gg 150000$ gives the stated lower bound, uniformly stronger than $600000/(49q)$. The **upper** bound is the width of the base-level arcs (odd: $4\cdot150000/q$, even: $8\cdot150000/q$, both $\le 8\cdot150000/q$). Coprimality $(a,q)=1$ is inherited from the major-arc definition.
--
--   This two-sided control is exactly what the character-sum core requires: the upper bound enters the conductor-$1$ (principal character) contribution, while the lower bound controls the secondary terms for the non-principal characters.
--
--   Source: `calr3/ternary-goldbach`, `TernaryGoldbach/MinorArcs/BaseGap2.lean`, theorem `gap_point` (two-sided form); book normalisation $\kappa=49$, $r_0=150000$; transported to the `AddCircle` major-arc normalisation.
-- source:
--   calr3/ternary-goldbach, TernaryGoldbach/MinorArcs/BaseGap2.lean, theorem gap_point (two-sided form); book normalisation kappa = 49, r_0 = 150000

import Definitions.hex_d8.hex_f2.Def_Helfgott_ArcCounting
open MeasureTheory
open scoped BigOperators Classical

namespace Helfgott

theorem etaStar_gap_point2_book (x : ℝ) (hx : (49 : ℝ) * 10 ^ 25 ≤ x)
    (α : AddCircle (1 : ℝ))
    (h1 : α ∈ majorArcs 8 150000 (x / 49))
    (h2 : α ∉ majorArcs 8 150000 x) :
    ∃ (q : ℕ) (a : ℤ), 1 ≤ q ∧ (q : ℝ) ≤ 300000 ∧ IsCoprime a (q : ℤ) ∧
      (600000 : ℝ) / (49 * (q : ℝ)) ≤
        dist α (((a : ℝ) / (q : ℝ)) : AddCircle (1 : ℝ)) * (x / 49) ∧
      dist α (((a : ℝ) / (q : ℝ)) : AddCircle (1 : ℝ)) * (x / 49) < 8 * 150000 / (q : ℝ) := by sorry

end Helfgott
