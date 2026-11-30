-- Prove2me | Theorems.hex_5e.hex_5c.Thm_JLPot_reg_convex
-- name    : JLPot.reg_convex
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T19:44:34.899727+00:00
-- url     : https://prove2.me/theorems/5e5c839b-275d-51c3-8856-c17d772bfd01
-- title:
--   Convexity consequences for first-price equilibria (Lipschitz CDFs, holder constraint)
-- statement:
--   Notation as in the definition `JLPot_Framework`: bidder $j\in\{0,\dots,n\}$ has a (value, bid) law $\mu_j$ on $\mathbb R^2$, bidders are independent, $B_j$ is the bid CDF of bidder $j$, $G_j=\prod_{k\ne j}B_k$ its competing CDF, $F=\prod_k B_k$ the CDF of the highest bid $b^*$, $M=\max_j v_j$ the highest value and $\hat\gamma=\max\{0,\inf\{t:F(t)>0\}\}$.
--
--   Let `FPEq μ sel V` hold, and assume $F>0$ on $(\hat\gamma,\infty)$ and no bid atoms above $\hat\gamma$. Then
--
--   1. every bid CDF $B_j$ is Lipschitz on each interval $[a,b]$ with $a>\hat\gamma$;
--   2. for a.e. type $(v,b)$ of bidder $j$, the function $t\mapsto (v-t)\,G_j(t)$ is nonincreasing on $[\max(b,\hat\gamma),\infty)$:
--   $$(v-t_2)\,G_j(t_2)\le (v-t_1)\,G_j(t_1)\qquad(\max(b,\hat\gamma)\le t_1\le t_2).$$
--
--   Both follow from the convexity of $1/F$ and $1/G_j$ on $(\hat\gamma,\infty)$ (Jin–Lu, Fact B / Lemma 2.12).
-- source:
--   Jin, Lu: The Price of Anarchy of First Price Auctions, arXiv:2207.01761 (main theorem, PoA = 1 - 1/e^2); Section 2, Lemmas 2.11-2.13 (convexity of 1/F)

import Mathlib
import Definitions.hex_1f.hex_c7.Def_JLPot_Framework

open MeasureTheory

namespace JLPot

theorem reg_convex {n : ℕ} (μ : Fin (n + 1) → Measure (ℝ × ℝ))
    (sel : (Fin (n + 1) → ℝ) → Fin (n + 1) → ℝ) (V : ℝ) (h : FPEq μ sel V)
    (hpos : ∀ t, lowBid μ < t → 0 < topCDF μ t)
    (hna : ∀ j t, lowBid μ < t → μ j {p : ℝ × ℝ | p.2 = t} = 0) :
    (∀ j a b, lowBid μ < a → ∃ K : NNReal, LipschitzOnWith K (bidCDF μ j) (Set.Icc a b)) ∧
    (∀ j, ∀ᵐ p ∂(μ j), ∀ t₁ t₂, max p.2 (lowBid μ) ≤ t₁ → t₁ ≤ t₂ →
      (p.1 - t₂) * compCDF μ j t₂ ≤ (p.1 - t₁) * compCDF μ j t₁) := by sorry

end JLPot
