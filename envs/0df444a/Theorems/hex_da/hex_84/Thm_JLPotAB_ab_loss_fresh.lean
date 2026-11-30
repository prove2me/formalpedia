-- Prove2me | Theorems.hex_da.hex_84.Thm_JLPotAB_ab_loss_fresh
-- name    : JLPotAB.ab_loss_fresh
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T20:13:08.791802+00:00
-- url     : https://prove2.me/theorems/da84027f-702a-5497-95a2-727eeadf11b4
-- title:
--   Loss of a winner via a fresh type and change of variables
-- statement:
--   Setting as in `JLPot_Framework`: independent (value, bid) laws $\mu_j$, $j\in\{0,\dots,n\}$, bid CDFs $B_j$, highest-bid CDF $F=\prod_j B_j$, and a level $g\ge0$ above which the regularity package `Reg μ g V` holds. For a profile $y$ write $M(y)=\max_j v_j$ and $b^*(y)=\max_j b_j$; $y[w\leftarrow p]$ replaces coordinate $w$ of $y$ by $p$. The hazard rates are $r_w(b)=B_w'(b)/B_w(b)$ (`rate`), $S(b)=\sum_w r_w(b)$ (`srate`), and $\ell(b)=b+1/S(b)$ (`ell`).
--
--   For every bidder $w$,
--   $$\int_{\{b>g\}}\mathbb E_y\Big[\mathbf 1\{b^*(y[w\leftarrow p])\le b\}\big(M(y[w\leftarrow p])-v\big)^+\Big]d\mu_w(p)\le\int_{(g,\infty)} r_w(b)\,\mathbb E_y\Big[\mathbf 1\{b^*(y)\le b\}\big(\max(M(y),\ell(b))-\max(\ell(b),v_w(y))\big)^+\Big]db .$$
--
--   A winner with bid $b$ has value at least $\ell(b)$ (winner optimality) and at least the value of any of its own types bidding below $b$ (monotonicity); replacing the winner by a fresh draw conditioned on bidding at most $b$ and changing variables with the density $B_w'$ gives the bound.
-- source:
--   Jin, Lu: The Price of Anarchy of First Price Auctions, arXiv:2207.01761; step of our potential-function proof of the main theorem (Dutch-auction loss accounting)

import Mathlib
import Definitions.hex_1f.hex_c7.Def_JLPot_Framework
import Definitions.hex_e0.hex_60.Def_JLPot_AB

open MeasureTheory Set

namespace JLPotAB
open JLPot

theorem ab_loss_fresh {n : ℕ} (μ : Fin (n + 1) → Measure (ℝ × ℝ)) (g V : ℝ) (h : Reg μ g V)
    (w : Fin (n + 1)) :
    ∫⁻ p, (if g < p.2 then ∫⁻ y, (if maxBid (Function.update y w p) ≤ p.2 then
        ENNReal.ofReal (maxVal (Function.update y w p) - p.1) else 0) ∂(Measure.pi μ)
        else 0) ∂(μ w) ≤
    ∫⁻ b in Ioi g, ENNReal.ofReal (rate μ w b) *
      ∫⁻ y, (if maxBid y ≤ b then
        ENNReal.ofReal (max (maxVal y) (ell μ b) - max (ell μ b) (y w).1) else 0)
        ∂(Measure.pi μ) := by sorry

end JLPotAB
