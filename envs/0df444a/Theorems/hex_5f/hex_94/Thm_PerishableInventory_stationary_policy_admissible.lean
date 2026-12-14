-- Prove2me | Theorems.hex_5f.hex_94.Thm_PerishableInventory_stationary_policy_admissible
-- name    : PerishableInventory.stationary_policy_admissible
-- status  : Proved
-- author  : @Ming Hu
-- created : 2026-12-14T04:07:20.561337+00:00
-- url     : https://prove2.me/theorems/5f94dc27-abaa-5be8-a047-cd6abc1aa51a
-- title:
--   Lemma 1, proof: an admissible policy that starts empty and uses the targets of a stationary policy with capped stock costs no more per period in the long run
-- statement:
--   Let daily demands be i.i.d. with law $\mu$, nonnegative, with finite mean, let the shelf life be $m\ge1$ and the costs $h>0$, $p>0$, $w\ge0$, suppose the newsvendor target $z^*=\inf\{y\ge0:\mathbb P(D\le y)\ge p/(p+h)\}$ is positive, and fix a set $A\subseteq[0,z^*]$ of allowed targets. Let $\pi$ be a stationary admissible policy whose targets lie in $A$ and whose available stock satisfies $0\le Y_t\le z^*$ in every period, and let $E_0$ be its expiry in period $0$. Then there is an admissible policy $\pi'$, for demands with law $\mu$ and starting from an empty store, whose targets lie in $A$ and whose long-run average cost satisfies
--
--   $$C(\pi')\ \le\ \mathbb E\big[h\,(Y_0-D_0)^++p\,(D_0-Y_0)^++w\,E_0\big].$$
--
--   This is the step of the proof of Lemma 1 (Clearing Cycles) in Online Appendix A.3 that relates the stationary restart to the optimum $C^*$, an infimum over admissible policies that start empty: in Steps 2 and 3, the restarted policy is admissible and its stationary version has the same average cost. Here $\pi'$ uses the targets of $\pi$ from period $0$ on; after the first clearing demand both stores are empty and coincide, and the extra cost before it has bounded expectation.
--
--   **Formalization Note** $\pi$ is a `StationaryPolicy μ m` from `perishable_inventory_stationary`, with periods $t\in\mathbb Z$, and its targets in $A$ and $0\le Y_t\le z^*$ are assumed at every date and sample point; $Y_0$ is `π.stock 0`, $E_0$ is `π.expiryAt 0`, and the right side is a lower Lebesgue integral in $[0,\infty]$. The statement asserts a demand environment `S` for $\mu$ and a policy `π' : Policy S` with targets in $A$ whose `avgCost S m h p w π'.y` is at most the right side; the proof takes the demands of $\pi$ in the periods $t\ge0$, with the same probability space and filtration, and the targets $y_0,y_1,\dots$ of $\pi$. $A$ need not be measurable.
-- source:
--   M. Hu (2026), A 1.543 Guarantee for Base-Stock Policies in Perishable Inventory Systems, working paper (manuscript of Dec 2026, not yet posted), Online Appendix A.3, proof of Lemma 1 (Clearing Cycles), Steps 2 and 3 (the restarted policy is admissible, and its stationary version has the same average cost).

import Mathlib
import Definitions.hex_66.hex_49.Def_perishable_inventory_onhand
import Definitions.hex_52.hex_87.Def_perishable_inventory_stationary
import Definitions.hex_52.hex_03.Def_perishable_inventory_marks

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology

namespace PerishableInventory

theorem stationary_policy_admissible (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hμ : μ (Set.Iio 0) = 0) (hint : Integrable id μ) (m : ℕ) (hm : 1 ≤ m) (h p w : ℝ)
    (hh : 0 < h) (hp : 0 < p) (hw : 0 ≤ w) (hz : 0 < nvTarget μ h p) (A : Set ℝ)
    (hAz : A ⊆ Set.Icc 0 (nvTarget μ h p)) (π : StationaryPolicy μ m)
    (hY : ∀ t ω, π.y t ω ∈ A ∧ 0 ≤ π.stock t ω ∧ π.stock t ω ≤ nvTarget μ h p) :
    ∃ (S : DemandEnv μ) (π' : Policy S), (∀ t ω, π'.y t ω ∈ A) ∧
      avgCost S m h p w π'.y ≤
        ∫⁻ ω, ENNReal.ofReal (h * max 0 (π.stock 0 ω - π.D 0 ω) +
          p * max 0 (π.D 0 ω - π.stock 0 ω) + w * π.expiryAt 0 ω) ∂π.P := by sorry

end PerishableInventory
