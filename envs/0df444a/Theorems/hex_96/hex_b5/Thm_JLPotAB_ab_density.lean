-- Prove2me | Theorems.hex_96.hex_b5.Thm_JLPotAB_ab_density
-- name    : JLPotAB.ab_density
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T20:13:14.6619+00:00
-- url     : https://prove2.me/theorems/96b5e2fd-a21c-4644-a2d4-ecd118340f3a
-- title:
--   Bid laws have density $B_w'$ above the bottom level
-- statement:
--   Setting as in `JLPot_Framework`: independent (value, bid) laws $\mu_j$, $j\in\{0,\dots,n\}$, bid CDFs $B_j$, highest-bid CDF $F=\prod_j B_j$, and a level $g\ge0$ above which the regularity package `Reg μ g V` holds. For a profile $y$ write $M(y)=\max_j v_j$ and $b^*(y)=\max_j b_j$; $y[w\leftarrow p]$ replaces coordinate $w$ of $y$ by $p$. The hazard rates are $r_w(b)=B_w'(b)/B_w(b)$ (`rate`), $S(b)=\sum_w r_w(b)$ (`srate`), and $\ell(b)=b+1/S(b)$ (`ell`).
--
--   For every bidder $w$ and every measurable $f:\mathbb R\to[0,\infty]$,
--   $$\int \mathbf 1\{b>g\}\,f(b)\,d\mu_w(v,b)=\int_{(g,\infty)} B_w'(b)\,f(b)\,db .$$
--
--   Since the bid CDF is Lipschitz on compact subintervals of $(g,\infty)$, the bid law restricted to $(g,\infty)$ is absolutely continuous with density $B_w'$.
-- source:
--   Jin, Lu: The Price of Anarchy of First Price Auctions, arXiv:2207.01761; step of our potential-function proof of the main theorem (Dutch-auction loss accounting)

import Mathlib
import Definitions.hex_1f.hex_c7.Def_JLPot_Framework
import Definitions.hex_e0.hex_60.Def_JLPot_AB

open MeasureTheory Set

namespace JLPotAB
open JLPot

theorem ab_density {n : ℕ} (μ : Fin (n + 1) → Measure (ℝ × ℝ)) (g V : ℝ) (h : Reg μ g V)
    (w : Fin (n + 1)) (f : ℝ → ENNReal) (hf : Measurable f) :
    ∫⁻ p, (if g < p.2 then f p.2 else 0) ∂(μ w) =
      ∫⁻ b in Ioi g, ENNReal.ofReal (deriv (bidCDF μ w) b) * f b := by sorry

end JLPotAB
