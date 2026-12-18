-- Prove2me | Theorems.hex_bc.hex_9c.Thm_ScreeningFrontiers_purify_chain
-- name    : ScreeningFrontiers.purify_chain
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T01:56:48.589363+00:00
-- url     : https://prove2.me/theorems/bc9cb0fd-c089-58c6-b7dc-106f6bd26f11
-- title:
--   Purification of a stochastically ordered chain of lotteries
-- statement:
--   Let $Y$ be a nonempty set of allocations ranked by a measurable $\psi$. Let $b_0, \dots, b_{n-1}$ be probability measures concentrated on $Y$ that increase in first-order stochastic dominance with respect to $\psi$: for every bounded measurable $h$ that is nondecreasing along $\psi$ on $Y$,
--   $$\mathbb E_{b_i}[h] \le \mathbb E_{b_{i+1}}[h].$$
--   Let $g_0, \dots, g_{n-1}$ be uniformly bounded measurable functions and $\varepsilon > 0$. Then there are $y_0, \dots, y_{n-1} \in Y$ with $\psi(y_0) \le \dots \le \psi(y_{n-1})$ and
--   $$\sum_{i} \mathbb E_{b_i}[g_i] \le \sum_i g_i(y_i) + \varepsilon .$$
--
--   This is the finite-type form of the purification lemma: a linear objective over a stochastically ordered chain of lotteries is matched, up to $\varepsilon$, by a deterministic monotone chain. The paper proves it with a monotone (Strassen) coupling.
-- source:
--   Frank Yang, Screening Frontiers, arXiv:2602.20087v2, Lemma 4 (Purification), p. 27, proof in Appendix A.1.4, pp. 55–56

import Mathlib
import Definitions.hex_e4.hex_4d.Def_ScreeningFrontiers_Mechanisms
import Definitions.hex_9a.hex_0d.Def_ScreeningFrontiers_Orders
import Definitions.hex_01.hex_81.Def_ScreeningFrontiers_GeneralizedFrontier
import Definitions.hex_30.hex_27.Def_ScreeningFrontiers_AdjLottery

open MeasureTheory Set

namespace ScreeningFrontiers

/-- **Purification of a stochastically ordered chain of lotteries** (arXiv:2602.20087v2, Lemma 4
and its proof, pp. 27 and 55–56, finite-type form). Let `ψ` rank the elements of `Y`, and let
`b 0 ⪯ b 1 ⪯ ⋯ ⪯ b (n-1)` be lotteries on `Y` ordered by first-order stochastic dominance with
respect to `ψ` (every bounded measurable test function that is nondecreasing along `ψ` on `Y` has
a weakly larger expectation under the later lottery). Then for every family of bounded measurable
functions `g i` and every `ε > 0`, some deterministic chain `y 0, …, y (n-1)` in `Y`, nondecreasing
along `ψ`, satisfies `∑ E_{b i}[g i] ≤ ∑ g i (y i) + ε`. -/
theorem purify_chain {X : Type*} [MeasurableSpace X] (Y : Set X) (hYne : Y.Nonempty)
    (ψ : X → ℝ) (hψ : Measurable ψ)
    (n : ℕ) (b : ℕ → Measure X) (hb : ∀ i < n, IsProbabilityMeasure (b i) ∧ b i Yᶜ = 0)
    (hst : ∀ i, i + 1 < n → ∀ h : X → ℝ, Measurable h → (∃ C, ∀ x, |h x| ≤ C) →
      (∀ x ∈ Y, ∀ y ∈ Y, ψ x ≤ ψ y → h x ≤ h y) → ∫ x, h x ∂(b i) ≤ ∫ x, h x ∂(b (i + 1)))
    (g : ℕ → X → ℝ) (hg : ∀ i < n, Measurable (g i)) (hgB : ∃ C, ∀ i < n, ∀ x, |g i x| ≤ C)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ y : ℕ → X, (∀ i < n, y i ∈ Y) ∧ (∀ i j, i ≤ j → j < n → ψ (y i) ≤ ψ (y j)) ∧
      ∑ i ∈ Finset.range n, ∫ x, g i x ∂(b i) ≤ ∑ i ∈ Finset.range n, g i (y i) + ε := by sorry

end ScreeningFrontiers
