-- Prove2me | Theorems.hex_6d.hex_a1.Thm_AutobidInapprox_ratio_horizon_ge_one
-- name    : AutobidInapprox.ratio_horizon_ge_one
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T05:28:58.496844+00:00
-- url     : https://prove2.me/theorems/6da14ed5-107d-5f69-9430-f2002f4c02ce
-- title:
--   Exact time-average RoS gives final cumulative ratio $r^{(T)}_i\ge 1$
-- statement:
--   Let $(m^{(t)},x^{(t)})_{t=1}^{T}$ be a second-price sequence satisfying the exact ($\beta=0$) time-average RoS constraints (Definition 4.1). Let $i$ be an autobidder whose cumulative payment after $T$ rounds is positive,
--
--   $$
--   P^{(T)}_i=\sum_{t=1}^{T}\sum_jx^{(t)}_{ij}p^{(t)}_j>0 .
--   $$
--
--   Then its cumulative value-to-payment ratio at the horizon (Definition 4.7) satisfies
--
--   $$
--   r^{(T)}_i=\frac{V^{(T)}_i}{P^{(T)}_i}\ge1 .
--   $$
--
--   So exact time-average RoS is exactly a statement about the final cumulative ratio of each paying autobidder. The responsiveness condition of Definition 4.7 (Item 3) concerns the intermediate ratios $r^{(t)}_i$, $t<T$, and asks the multipliers to react when these stay above $1+s$.
-- source:
--   arXiv:2602.09110v1 (Tight Inapproximability for Welfare-Maximizing Autobidding Equilibria), Definition 4.1, Item 4 (p. 19) and the cumulative ratio of Definition 4.7 (p. 21)

import Mathlib
import Definitions.hex_06.hex_93.Def_AutobidInapprox_Responsive

noncomputable section
open Classical

namespace AutobidInapprox
/-- **Exact time-average RoS means a final ratio of at least one** (Definitions 4.1 and 4.7,
arXiv:2602.09110v1, pp. 18-21). If `(m, x)` is a second-price sequence of length `T` satisfying the
exact (`β = 0`) time-average RoS constraints and autobidder `i` has positive cumulative payment after
`T` rounds, then its cumulative value-to-payment ratio at the horizon satisfies `r^{(T)}_i ≥ 1`. -/
theorem ratio_horizon_ge_one {N S : Type} [Fintype N] [Fintype S] (I : Instance N S) (T : ℕ)
    (m : ℕ → N → ℝ) (x : ℕ → N → S → ℝ) (h : I.IsSecondPriceSeq T 0 m x) (i : N)
    (hP : 0 < I.cumPayment m x i T) : 1 ≤ I.ratio m x i T := by
  sorry

end AutobidInapprox
