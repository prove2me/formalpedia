-- Prove2me | Theorems.hex_74.hex_40.Thm_PerishableInventory_cycle_restart_stationary
-- name    : PerishableInventory.cycle_restart_stationary
-- status  : Proved
-- author  : @Ming Hu
-- created : 2026-12-14T04:07:26.652433+00:00
-- url     : https://prove2.me/theorems/74408e91-fa29-5245-81ad-25dfa2443409
-- title:
--   Lemma 1, Steps 2 and 3 of the proof: restarting a policy after every clearing demand gives a stationary policy whose cost per period is the clearing probability times its cycle cost
-- statement:
--   Let daily demands be i.i.d. with law $\mu$, nonnegative, with finite mean, let the shelf life be $m\ge1$ and the costs $h>0$, $p>0$, $w\ge0$, suppose the newsvendor target $z^*=\inf\{y\ge0:\mathbb P(D\le y)\ge p/(p+h)\}$ is positive, and let $\alpha=\mathbb P(D\ge z^*)$. Fix a measurable set $A\subseteq[0,z^*]$ of allowed targets, and let $\pi$ be an admissible policy whose targets lie in $A$, with cycle cost $K(\pi)$, its expected total cost from an empty store through the first clearing demand, the first period with $D_t\ge z^*$. Then there is a stationary admissible policy $\pi'$ whose targets lie in $A$, whose available stock satisfies $0\le Y'_t\le z^*$ in every period, and whose expected cost per period is
--
--   $$\mathbb E\big[h\,(Y'_0-D_0)^++p\,(D_0-Y'_0)^++w\,E'_0\big]\ =\ \alpha\,K(\pi),$$
--
--   where $E'_0$ is its expiry in period $0$.
--
--   This is Steps 2 and 3 of the proof of Lemma 1 (Clearing Cycles) in Online Appendix A.3: the policy is restarted after every clearing demand, with independent randomization in each cycle, and run over a two-sided sequence of demands, in each period as if restarted after the most recent earlier clearing demand, which exists with probability one. The result is stationary, and its cost per period is the expected cycle cost divided by the mean cycle length $1/\alpha$.
--
--   **Formalization Note** $\pi$ is a policy on a demand environment `S` (`Policy S`), with targets in $A$ at every date and sample point, and $K(\pi)$ is the lower Lebesgue integral of $\sum_{t<N}c_t$, where $c_t$ is `periodCost` and $N$ is `clearingLength (fun k => S.D k ω) (nvTarget μ h p) 0`. A stationary admissible policy is `StationaryPolicy μ m` from `perishable_inventory_stationary`: periods $t\in\mathbb Z$, demands with law $\mu$ that are independent of the information available when the order is placed, stock-by-age and target processes adapted to the filtration that follow the FIFO dynamics, and a joint law that is invariant under time shifts. Its cost per period is the lower Lebesgue integral of the cost of period $0$, with $Y'_0$ the stock `π'.stock 0` and $E'_0$ the expiry `π'.expiryAt 0`, and both sides lie in $[0,\infty]$. Measurability of $A$ is used to put $\pi$ in a canonical form that draws each target from its conditional law given the history, using a uniform random variable, with values in $A$.
-- source:
--   M. Hu (2026), A 1.543 Guarantee for Base-Stock Policies in Perishable Inventory Systems, working paper (manuscript of Dec 2026, not yet posted), Online Appendix A.3, proof of Lemma 1 (Clearing Cycles), Steps 2 and 3, for targets in a measurable set A within [0, z*].

import Mathlib
import Definitions.hex_66.hex_49.Def_perishable_inventory_onhand
import Definitions.hex_52.hex_87.Def_perishable_inventory_stationary
import Definitions.hex_52.hex_03.Def_perishable_inventory_marks

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology

namespace PerishableInventory

theorem cycle_restart_stationary (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hμ : μ (Set.Iio 0) = 0) (hint : Integrable id μ) (m : ℕ) (hm : 1 ≤ m) (h p w : ℝ)
    (hh : 0 < h) (hp : 0 < p) (hw : 0 ≤ w) (hz : 0 < nvTarget μ h p) (A : Set ℝ)
    (hA : MeasurableSet A) (hAz : A ⊆ Set.Icc 0 (nvTarget μ h p)) (S : DemandEnv μ)
    (π : Policy S) (hy : ∀ t ω, π.y t ω ∈ A) :
    ∃ π' : StationaryPolicy μ m,
      (∀ t ω, π'.y t ω ∈ A ∧ 0 ≤ π'.stock t ω ∧ π'.stock t ω ≤ nvTarget μ h p) ∧
      ∫⁻ ω, ENNReal.ofReal (h * max 0 (π'.stock 0 ω - π'.D 0 ω) +
          p * max 0 (π'.D 0 ω - π'.stock 0 ω) + w * π'.expiryAt 0 ω) ∂π'.P =
        μ (Set.Ici (nvTarget μ h p)) *
          ∫⁻ ω, ∑ t ∈ Finset.range (clearingLength (fun k => S.D k ω) (nvTarget μ h p) 0),
            ENNReal.ofReal (periodCost m h p w (fun k => S.D k ω) (fun k => π.y k ω) t) ∂S.P := by
  sorry

end PerishableInventory
