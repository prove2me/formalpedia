-- Prove2me | Theorems.hex_77.hex_7e.Thm_Helfgott_etaStar_gap_delta_extract_book
-- name    : Helfgott.etaStar_gap_delta_extract_book
-- status  : Proved
-- author  : @Barry_Wu
-- created : 2026-12-08T15:37:14.559828+00:00
-- url     : https://prove2.me/theorems/777ec295-2de8-59f5-987c-fdcbb8c5ab2c
-- title:
--   Base gap: extracting the real displacement $\delta$ from the circle distance
-- statement:
--   ## Extracting the displacement $\delta$ at a rational point
--
--   Let $x\ge 49\cdot 10^{25}$, $y=x/49$, $q\le 300000$, $a\in\mathbb Z$, and let $\alpha$ be a point of the circle $\mathbb R/\mathbb Z$ whose distance to $a/q$ satisfies
--   $$\frac{600000}{49q}\;\le\;\operatorname{dist}\Bigl(\alpha,\frac aq\Bigr)\,y\; <\; \frac{8\cdot 150000}{q}.$$
--   Then there is a real number $\delta$ such that, as points of $\mathbb R/\mathbb Z$,
--   $$\alpha=\frac aq+\frac{\delta}{y},$$
--   and such that $\delta$ inherits exactly the two one-sided bounds
--   $$\frac{600000}{49q}\le|\delta|<\frac{8\cdot150000}{q}.$$
--
--   The point is that the circle distance fixes the *canonical* representative: taking the representative of $\alpha-a/q$ in $(-\tfrac12,\tfrac12]$ makes $|\delta|$ equal to the circle distance multiplied by $y$, so nothing is lost in passing from the geometric hypothesis (a `dist` bound) to the analytic one (a bound on a genuine real number $\delta$). This is the interface layer between the geometric gap lemma `etaStar_gap_point2_book` and the character-sum core `etaStar_gap_character_bound2_book`.
--
--   Source: `calr3/ternary-goldbach`, `TernaryGoldbach/MinorArcs/BaseGap2.lean` (the `set δ := (α - a/q) * y` step of `norm_S_etaStar_le_gap`).

import Mathlib
open MeasureTheory
open scoped BigOperators Classical

namespace Helfgott

theorem etaStar_gap_delta_extract_book (x : ℝ) (hx : (49 : ℝ) * 10 ^ 25 ≤ x)
    (q : ℕ) (a : ℤ) (hq : 1 ≤ q) (hqle : (q : ℝ) ≤ 300000)
    (α : AddCircle (1 : ℝ))
    (hlo : (600000 : ℝ) / (49 * (q : ℝ)) ≤
      dist α (((a : ℝ) / (q : ℝ)) : AddCircle (1 : ℝ)) * (x / 49))
    (hhi : dist α (((a : ℝ) / (q : ℝ)) : AddCircle (1 : ℝ)) * (x / 49) < 8 * 150000 / (q : ℝ)) :
    ∃ δ : ℝ, (((δ / (x / 49) : ℝ)) : AddCircle (1 : ℝ)) =
        α - (((a : ℝ) / (q : ℝ)) : AddCircle (1 : ℝ)) ∧
      (600000 : ℝ) / (49 * (q : ℝ)) ≤ |δ| ∧ |δ| < 8 * 150000 / (q : ℝ) := by sorry

end Helfgott
