-- Prove2me | Theorems.hex_c8.hex_d5.Thm_AutobidInapprox_gap_needs_large_spread
-- name    : AutobidInapprox.gap_needs_large_spread
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T08:55:21.180407+00:00
-- url     : https://prove2.me/theorems/c8d54980-4898-567c-9a3b-1a40936e6a8d
-- title:
--   A welfare gap $2-\varepsilon$ needs multipliers differing by a factor $1/\varepsilon$
-- statement:
--   Let $I$ be an instance with nonnegative values, no reserve prices, and at least one autobidder. Let $(m,x)$ be an autobidding equilibrium (Definition 2.1) with positive welfare, and suppose that for some $\varepsilon>0$
--
--   $$
--   (2-\varepsilon)\,\mathrm{Wel}(x)\;\le\;\sup_{x^*}\mathrm{Wel}(x^*).
--   $$
--
--   Then there are autobidders $i,i'$ with
--
--   $$
--   m_{i'}\;\le\;\varepsilon\,m_i ,
--   $$
--
--   that is, the ratio of the largest to the smallest multiplier is at least $1/\varepsilon$.
--
--   Theorem 3.14 shows that it is NP-hard to approximate the welfare-optimal equilibrium within $2-\varepsilon$, and its reduction produces equilibria whose welfare is close to a $1/2$ fraction of the optimum. This statement shows such bad equilibria must contain multipliers that differ by a factor of order $1/\varepsilon$. In particular, the cap must satisfy $M\ge1/\varepsilon$, and the hard instances cannot be built from multipliers within a bounded range of each other.
-- source:
--   arXiv:2602.09110v1 (Tight Inapproximability for Welfare-Maximizing Autobidding Equilibria), Definition 2.1 (p. 8), Proposition 2.6 (p. 9) and its proof in Section A.1 (p. 26), Theorem 3.14 (p. 17)

import Mathlib
import Definitions.hex_20.hex_f4.Def_AutobidInapprox_Objectives

noncomputable section
open Classical

namespace AutobidInapprox

/-- **A welfare gap `2 − ε` needs multipliers that differ by a factor `1/ε`** (refinement of
Proposition 2.6, arXiv:2602.09110v1, p. 9 and Section A.1, p. 26, in view of the hardness
thresholds of Theorem 3.14, p. 17). On an instance with nonnegative values, no reserve prices and at
least one autobidder, if an autobidding equilibrium `(m, x)` with positive welfare satisfies
`(2 − ε) · Wel(x) ≤ sup_{x*} Wel(x*)` for some `ε > 0`, then there are autobidders `i, i'` whose
multipliers satisfy `m_{i'} ≤ ε · m_i`. -/
theorem gap_needs_large_spread {N S : Type} [Fintype N] [Fintype S] [Nonempty N]
    (I : Instance N S) (hv : ∀ i j, 0 ≤ I.val i j) (hNR : I.NoReserve) (m : N → ℝ)
    (x : N → S → ℝ) (heq : I.IsEquilibrium m x) (ε : ℝ) (hε : 0 < ε)
    (hW : 0 < I.welfare x) (hgap : (2 - ε) * I.welfare x ≤ I.optAllocWelfare) :
    ∃ i i', m i' ≤ ε * m i := by
  sorry

end AutobidInapprox
