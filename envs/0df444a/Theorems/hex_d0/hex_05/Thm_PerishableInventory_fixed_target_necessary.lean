-- Prove2me | Theorems.hex_d0.hex_05.Thm_PerishableInventory_fixed_target_necessary
-- name    : PerishableInventory.fixed_target_necessary
-- status  : Proved
-- author  : @Ming Hu
-- created : 2026-12-14T04:07:25.837799+00:00
-- url     : https://prove2.me/theorems/d0058650-3070-59c5-a81a-9d1f2f9434d0
-- title:
--   Lemma 3 (necessary conditions for an optimal fixed target)
-- statement:
--   Let daily demands $D_1,D_2,\dots$ be i.i.d. with law $\mu$, nonnegative, with finite mean, let the shelf life be $m\ge1$ and the costs $h>0$, $p>0$, $w\ge0$, and suppose the newsvendor target $z^*=\inf\{y\ge0:\mathbb P(D\le y)\ge p/(p+h)\}$ is positive. For a fixed target $s\ge0$, let $W(s)=\lim_{n\to\infty}\mathbb EP_n(s)/n$ be the mean expiry per period (Proposition 1), $W'_+(s)$ its right derivative, $b(s)$ the long-run fraction of days on which some units expire when the store orders up to $s$ every period, and $C(s)$ the long-run average cost of that policy, and let $C^*$ be the unrestricted optimum. Then:
--
--   1. If a fixed target $s\in[0,z^*]$ attains the unrestricted optimum, $C(s)=C^*$, then $W$ has a right derivative at $s$, and $$p-(p+h)\,\mathbb P(D\le s)\ \le\ w\,W'_+(s)\qquad\text{and}\qquad p-(p+h)\,\mathbb P(D<s)\ \ge\ w\,b(s).$$
--   2. If, in addition, $m\ge2$ and daily demand is continuous, $\mathbb P(D=a)=0$ for every $a$, then (a) no target $s\in[0,z^*)$ satisfies both conditions of claim 1; (b) if some fixed target $s\in\mathbb R$ attains the unrestricted optimum, then so does $z^*$; and (c) if $w>0$, some fixed target attains the unrestricted optimum if and only if $b(z^*)=0$.
--
--   Claims 1, 2(a) and 2(b) are Lemma 2 (Necessary Conditions for an Optimal Fixed Target), proved in Online Appendix B.5; it shows that $z^*$ is the target to examine for exact optimality. Claim 2(c) is the conclusion the paper draws after the lemma by combining it with Theorem 3: with continuous demand, $m\ge2$ and $w>0$, some fixed target attains the unrestricted optimum if and only if no inventory expires under $z^*$.
--
--   **Formalization Note** Demands are those of a demand environment `S`, numbered from $0$. $W$ is passed as a function with $\mathbb EP_n(\sigma)/n\to W(\sigma)$ for every $\sigma\ge0$, where $P_n(\sigma)$ is `packing m n` on the demands of `S` at the constant target $\sigma$; Proposition 1 (item `base_stock_average_cost`) shows that the limit exists. The first condition states that some $d$ satisfies `HasDerivWithinAt W d (Set.Ici s) s`, so that $d=W'_+(s)$, and $p-(p+h)\,\mathbb P(D\le s)\le wd$. $b(s)$ is `expiryFrequency S m s`, the $\limsup$ of $n^{-1}\sum_{t<n}\mathbb P(E_t>0)$, a value in $[0,\infty]$ that is at most one and enters through `toReal`. Continuity of demand is the absence of atoms. In claims 2(b) and 2(c), fixed targets range over all reals; a negative target acts as $0$. $C(s)$ is `avgCost S m h p w (fun _ _ => s)` and $C^*$ is `optCost μ m h p w`, both in $[0,\infty]$.
-- source:
--   M. Hu (2026), A 1.543 Guarantee for Base-Stock Policies in Perishable Inventory Systems, working paper, arXiv:2612.23335 (https://arxiv.org/abs/2612.23335), Section 4.4, Lemma 2 (Necessary Conditions for an Optimal Fixed Target) and the paragraph after it, pp. 16-17; proof in Online Appendix B.5, pp. ec21-ec22.

import Mathlib
import Definitions.hex_66.hex_49.Def_perishable_inventory_onhand

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology

namespace PerishableInventory

theorem fixed_target_necessary (μ : Measure ℝ) [IsProbabilityMeasure μ] (hμ : μ (Set.Iio 0) = 0)
    (hint : Integrable id μ) (m : ℕ) (hm : 1 ≤ m) (h p w : ℝ) (hh : 0 < h) (hp : 0 < p)
    (hw : 0 ≤ w) (hz : 0 < nvTarget μ h p) (S : DemandEnv μ) (W : ℝ → ℝ)
    (hW : ∀ σ, 0 ≤ σ → Tendsto (fun n : ℕ =>
      (∫ ω, packing m n (fun k => S.D k ω) (fun _ => σ) ∂S.P) / n) atTop (𝓝 (W σ))) :
    (∀ s ∈ Set.Icc 0 (nvTarget μ h p), avgCost S m h p w (fun _ _ => s) = optCost μ m h p w →
      (∃ d, HasDerivWithinAt W d (Set.Ici s) s ∧ p - (p + h) * (μ (Set.Iic s)).toReal ≤ w * d) ∧
      w * (expiryFrequency S m s).toReal ≤ p - (p + h) * (μ (Set.Iio s)).toReal) ∧
    (2 ≤ m → (∀ a : ℝ, μ {a} = 0) →
      (∀ s ∈ Set.Ico 0 (nvTarget μ h p), ¬ ((∃ d, HasDerivWithinAt W d (Set.Ici s) s ∧
          p - (p + h) * (μ (Set.Iic s)).toReal ≤ w * d) ∧
          w * (expiryFrequency S m s).toReal ≤ p - (p + h) * (μ (Set.Iio s)).toReal)) ∧
      ((∃ s : ℝ, avgCost S m h p w (fun _ _ => s) = optCost μ m h p w) →
        avgCost S m h p w (fun _ _ => nvTarget μ h p) = optCost μ m h p w) ∧
      (0 < w → ((∃ s : ℝ, avgCost S m h p w (fun _ _ => s) = optCost μ m h p w) ↔
        expiryFrequency S m (nvTarget μ h p) = 0))) := by sorry

end PerishableInventory
