-- Prove2me | Theorems.hex_a3.hex_2f.Thm_JLPot_abstract_bound
-- name    : JLPot.abstract_bound
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T19:44:33.787885+00:00
-- url     : https://prove2.me/theorems/a32f53a6-afd0-5d34-8491-698f6cd2fdea
-- title:
--   Potential bound on the welfare loss above the bottom bid
-- statement:
--   Notation as in the definition `JLPot_Framework`: bidder $j\in\{0,\dots,n\}$ has a (value, bid) law $\mu_j$ on $\mathbb R^2$, bidders are independent, $B_j$ is the bid CDF of bidder $j$, $G_j=\prod_{k\ne j}B_k$ its competing CDF, $F=\prod_k B_k$ the CDF of the highest bid $b^*$, $M=\max_j v_j$ the highest value and $\hat\gamma=\max\{0,\inf\{t:F(t)>0\}\}$.
--
--   Let $g\ge0$ and $V$ be reals and assume the regularity package `Reg μ g V` (no bid atoms above $g$, $F>0$ on $(g,\infty)$, locally Lipschitz bid CDFs above $g$, values in $[0,V]$ monotone in bids above $g$, the holder constraint and the winner's optimality condition). Then
--
--   $$\mathbb E\big[M\,\mathbf 1\{b^*>g\}\big]-\sum_j \mathbb E_{(v,b)\sim\mu_j}\big[v\,G_j(b)\,\mathbf 1\{b>g\}\big]\;\le\; e^{-2}\,\mathbb E[M].$$
--
--   The subtracted sum is the expected value of the winner on the event $\{b^*>g\}$, so the left side is the welfare loss above the bottom level; this is the core analytic estimate of the Jin–Lu $1-1/e^2$ bound.
-- source:
--   Jin, Lu: The Price of Anarchy of First Price Auctions, arXiv:2207.01761 (main theorem, PoA = 1 - 1/e^2); core estimate (potential/Dutch-auction argument replacing Sections 3-5 of Jin-Lu)

import Mathlib
import Definitions.hex_1f.hex_c7.Def_JLPot_Framework

open MeasureTheory

namespace JLPot

theorem abstract_bound {n : ℕ} (μ : Fin (n + 1) → Measure (ℝ × ℝ)) (g V : ℝ)
    (h : Reg μ g V) :
    (∫ x, (if g < maxBid x then maxVal x else 0) ∂(Measure.pi μ)) -
      ∑ j, ∫ p, (if g < p.2 then p.1 * compCDF μ j p.2 else 0) ∂(μ j) ≤
      Real.exp (-2) * ∫ x, maxVal x ∂(Measure.pi μ) := by sorry

end JLPot
