-- Prove2me | Theorems.hex_9f.hex_2e.Thm_AutobidInapprox_gap_needs_value_ratio
-- name    : AutobidInapprox.gap_needs_value_ratio
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T09:24:19.304549+00:00
-- url     : https://prove2.me/theorems/9f2e1ae8-02ef-5efa-a47b-da2c77eedac2
-- title:
--   A welfare gap $2-\varepsilon$ needs values differing by a factor $1/\varepsilon$ on some item
-- statement:
--   Let $I$ be an instance with nonnegative values, no reserve prices, and at least one autobidder. Let $(m,x)$ be an autobidding equilibrium (Definition 2.1), and let $0<\varepsilon\le1$. Suppose the equilibrium is strictly worse than a $(2-\varepsilon)$-approximation:
--
--   $$
--   (2-\varepsilon)\,\mathrm{Wel}(x)\;<\;\sup_{x^*}\mathrm{Wel}(x^*).
--   $$
--
--   Then some item $j$ has two autobidders $i,i'$ with
--
--   $$
--   0\;<\;v_{ij}\;<\;\varepsilon\,v_{i'j},
--   $$
--
--   so on that item some positive value is smaller than another value by more than a factor $1/\varepsilon$.
--
--   Theorem 3.14 shows that it is NP-hard to approximate the optimal equilibrium welfare within $2-\varepsilon$. This statement identifies a necessary feature of the instances behind such gaps: they must contain items valued very differently by different autobidders, as in the gadgets of Section 3. On instances where positive values on each item are within a factor $1/\varepsilon$ of each other, every equilibrium is a $(2-\varepsilon)$-approximation.
-- source:
--   arXiv:2602.09110v1 (Tight Inapproximability for Welfare-Maximizing Autobidding Equilibria), Definition 2.1 (p. 8), Proposition 2.6 (p. 9) and its proof in Section A.1 (p. 26), Theorem 3.14 (p. 17)

import Mathlib
import Definitions.hex_20.hex_f4.Def_AutobidInapprox_Objectives

noncomputable section
open Classical

namespace AutobidInapprox

/-- **A welfare gap `2 − ε` needs values differing by a factor `1/ε` on some item** (refinement of
Proposition 2.6, arXiv:2602.09110v1, p. 9 and Section A.1, p. 26, in view of Theorem 3.14, p. 17).
On an instance with nonnegative values, no reserve prices and at least one autobidder, if an
autobidding equilibrium `(m, x)` satisfies `(2 − ε) · Wel(x) < sup_{x*} Wel(x*)` for some
`0 < ε ≤ 1`, then some item `j` has autobidders `i, i'` with `0 < v_{ij} < ε · v_{i'j}`. -/
theorem gap_needs_value_ratio {N S : Type} [Fintype N] [Fintype S] [Nonempty N]
    (I : Instance N S) (hv : ∀ i j, 0 ≤ I.val i j) (hNR : I.NoReserve) (m : N → ℝ)
    (x : N → S → ℝ) (heq : I.IsEquilibrium m x) (ε : ℝ) (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hgap : (2 - ε) * I.welfare x < I.optAllocWelfare) :
    ∃ i i' j, 0 < I.val i j ∧ I.val i j < ε * I.val i' j := by
  sorry

end AutobidInapprox
