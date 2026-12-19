-- Prove2me | Theorems.hex_4f.hex_9c.Thm_AutobidInapprox_approx_gap_needs_value_ratio
-- name    : AutobidInapprox.approx_gap_needs_value_ratio
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T09:40:19.405831+00:00
-- url     : https://prove2.me/theorems/4f9cdc8a-0b5b-5173-ae04-5bc9e1ce0ec3
-- title:
--   Approximate equilibria with a large welfare gap need values differing by a factor $1/\varepsilon$
-- statement:
--   Let $I$ be a valid instance with at least one autobidder, let $0\le\beta\le1$, and let $(m,x)$ be a $\beta$-approximate autobidding equilibrium (Definition 2.5). Let $y$ be any allocation and $0<\varepsilon\le1$. Suppose
--
--   $$
--   \bigl((2-\beta)-(1-\beta)\varepsilon\bigr)\,\mathrm{Wel}(x)\;<\;(1-\beta)\,\mathrm{Wel}(y).
--   $$
--
--   Then some item $j$ has autobidders $i,i'$ with
--
--   $$
--   0\;<\;v_{ij}\;<\;\varepsilon\,v_{i'j}.
--   $$
--
--   For exact equilibria ($\beta=0$), the hypothesis is $(2-\varepsilon)\mathrm{Wel}(x)<\mathrm{Wel}(y)$. Hence approximate equilibria whose welfare falls this far below some allocation can only exist on instances with an item whose values differ by more than a factor $1/\varepsilon$, whatever the multipliers.
-- source:
--   arXiv:2602.09110v1 (Tight Inapproximability for Welfare-Maximizing Autobidding Equilibria), Definition 2.5 (p. 9), Proposition 2.6 (p. 9) and its proof in Section A.1 (p. 26)

import Mathlib
import Definitions.hex_93.hex_c4.Def_AutobidInapprox_ApproxEquilibrium
import Definitions.hex_20.hex_f4.Def_AutobidInapprox_Objectives

noncomputable section
open Classical

namespace AutobidInapprox

/-- **Approximate equilibria with a large welfare gap need values differing by a factor `1/ε`**
(Definition 2.5, arXiv:2602.09110v1, p. 9, with the accounting of Proposition 2.6, p. 9 and
Section A.1, p. 26). Let `(m, x)` be a `β`-approximate autobidding equilibrium with `0 ≤ β ≤ 1` on a
valid instance with at least one autobidder, let `y` be an allocation and `0 < ε ≤ 1`. If
`((2 − β) − (1 − β) ε) · Wel(x) < (1 − β) · Wel(y)`, then some item `j` has autobidders `i, i'` with
`0 < v_{ij} < ε · v_{i'j}`. For `β = 0` the hypothesis reads `(2 − ε) · Wel(x) < Wel(y)`. -/
theorem approx_gap_needs_value_ratio {N S : Type} [Fintype N] [Fintype S] [Nonempty N]
    (I : Instance N S) (hV : I.Valid) (β : ℝ) (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) (m : N → ℝ)
    (x y : N → S → ℝ) (heq : I.IsApproxEquilibrium β m x) (hy : IsAllocation y) (ε : ℝ)
    (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hgap : ((2 - β) - (1 - β) * ε) * I.welfare x < (1 - β) * I.welfare y) :
    ∃ i i' j, 0 < I.val i j ∧ I.val i j < ε * I.val i' j := by
  sorry

end AutobidInapprox
