-- Prove2me | Theorems.hex_97.hex_f9.Thm_JLPot_fw_bound
-- name    : JLPot.fw_bound
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T19:44:35.118907+00:00
-- url     : https://prove2.me/theorems/97f977e0-585f-508f-bbc0-434447c4e6c2
-- title:
--   Jin–Lu bound in value–bid form
-- statement:
--   Notation as in the definition `JLPot_Framework`: bidder $j\in\{0,\dots,n\}$ has a (value, bid) law $\mu_j$ on $\mathbb R^2$, bidders are independent, $B_j$ is the bid CDF of bidder $j$, $G_j=\prod_{k\ne j}B_k$ its competing CDF, $F=\prod_k B_k$ the CDF of the highest bid $b^*$, $M=\max_j v_j$ the highest value and $\hat\gamma=\max\{0,\inf\{t:F(t)>0\}\}$.
--
--   If `FPEq μ sel V` holds (a mixed Bayes–Nash equilibrium of the first-price auction with independent values in $[0,V]$, no overbidding, a tie rule selecting a highest bidder, and negative bids rejected), then
--
--   $$\big(1-e^{-2}\big)\,\mathbb E\Big[\max_j v_j\Big]\;\le\;\mathbb E[\text{welfare}].$$
--
--   This is the Jin–Lu theorem that the price of anarchy of the first-price auction is at least $1-1/e^2\approx0.8647$.
-- source:
--   Jin, Lu: The Price of Anarchy of First Price Auctions, arXiv:2207.01761 (main theorem, PoA = 1 - 1/e^2); main theorem

import Mathlib
import Definitions.hex_1f.hex_c7.Def_JLPot_Framework

open MeasureTheory

namespace JLPot

theorem fw_bound {n : ℕ} (μ : Fin (n + 1) → Measure (ℝ × ℝ))
    (sel : (Fin (n + 1) → ℝ) → Fin (n + 1) → ℝ) (V : ℝ) (h : FPEq μ sel V) :
    (1 - Real.exp (-2)) * ∫ x, maxVal x ∂(Measure.pi μ) ≤
      ∫ x, welfare sel x ∂(Measure.pi μ) := by sorry

end JLPot
