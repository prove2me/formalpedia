-- Prove2me | Theorems.hex_c0.hex_b0.Thm_JLPot_reg_basic
-- name    : JLPot.reg_basic
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T19:44:36.913601+00:00
-- url     : https://prove2.me/theorems/c0b07382-f499-57ee-9e34-74ddc6920a26
-- title:
--   Basic regularity of first-price equilibria above the bottom bid
-- statement:
--   Notation as in the definition `JLPot_Framework`: bidder $j\in\{0,\dots,n\}$ has a (value, bid) law $\mu_j$ on $\mathbb R^2$, bidders are independent, $B_j$ is the bid CDF of bidder $j$, $G_j=\prod_{k\ne j}B_k$ its competing CDF, $F=\prod_k B_k$ the CDF of the highest bid $b^*$, $M=\max_j v_j$ the highest value and $\hat\gamma=\max\{0,\inf\{t:F(t)>0\}\}$.
--
--   Let `FPEq μ sel V` hold (a first-price Bayes–Nash equilibrium with values in $[0,V]$ and a tie rule selecting highest bidders). Then
--
--   1. $F(t)>0$ for every $t>\hat\gamma$;
--   2. no bidder has a bid atom above $\hat\gamma$: $\mu_j(b=t)=0$ for $t>\hat\gamma$;
--   3. values are monotone in bids above $\hat\gamma$: for a.e. pair of types $(v,b)$, $(v',b')$ of the same bidder with $b>\hat\gamma$ and $b'<b$ we have $v'\le v$;
--   4. for a.e. type $(v,b)$ of bidder $j$ with $b>\hat\gamma$ and every $c\in(\hat\gamma,b]$,
--   $$(v-c)\,G_j(c)\le (v-b)\,G_j(b).$$
--
--   These are the standard structural properties of first-price equilibria (Jin–Lu, Lemmas 2.4–2.10).
-- source:
--   Jin, Lu: The Price of Anarchy of First Price Auctions, arXiv:2207.01761 (main theorem, PoA = 1 - 1/e^2); Section 2, Lemmas 2.4-2.10

import Mathlib
import Definitions.hex_1f.hex_c7.Def_JLPot_Framework

open MeasureTheory

namespace JLPot

theorem reg_basic {n : ℕ} (μ : Fin (n + 1) → Measure (ℝ × ℝ))
    (sel : (Fin (n + 1) → ℝ) → Fin (n + 1) → ℝ) (V : ℝ) (h : FPEq μ sel V) :
    (∀ t, lowBid μ < t → 0 < topCDF μ t) ∧
    (∀ j t, lowBid μ < t → μ j {p : ℝ × ℝ | p.2 = t} = 0) ∧
    (∀ j, ∀ᵐ p ∂(μ j), ∀ᵐ q ∂(μ j), lowBid μ < p.2 → q.2 < p.2 → q.1 ≤ p.1) ∧
    (∀ j, ∀ᵐ p ∂(μ j), lowBid μ < p.2 → ∀ c, lowBid μ < c → c ≤ p.2 →
      (p.1 - c) * compCDF μ j c ≤ (p.1 - p.2) * compCDF μ j p.2) := by sorry

end JLPot
