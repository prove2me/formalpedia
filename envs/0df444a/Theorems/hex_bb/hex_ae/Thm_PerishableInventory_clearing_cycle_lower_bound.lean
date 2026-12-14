-- Prove2me | Theorems.hex_bb.hex_ae.Thm_PerishableInventory_clearing_cycle_lower_bound
-- name    : PerishableInventory.clearing_cycle_lower_bound
-- status  : Proved
-- author  : @Ming Hu
-- created : 2026-12-14T04:07:25.178066+00:00
-- url     : https://prove2.me/theorems/bbae7792-a23f-51f5-9a42-e1ab2df6471d
-- title:
--   Lemma 1, Step 1 of the proof: a policy with targets between zero and the newsvendor target pays per period at least the clearing probability times the best expected cycle cost
-- statement:
--   Let daily demands $D_1,D_2,\dots$ be i.i.d. with law $\mu$, nonnegative, with finite mean, let the shelf life be $m\ge1$ and the costs $h>0$, $p>0$, $w\ge0$, suppose the newsvendor target $z^*=\inf\{y\ge0:\mathbb P(D\le y)\ge p/(p+h)\}$ is positive, and let $\alpha=\mathbb P(D\ge z^*)$. Fix a set $A\subseteq[0,z^*]$ of allowed targets. The cycle cost of a policy is its expected total cost from an empty store through the first clearing demand, the first period with $D_t\ge z^*$; let $C^*_{\rm cyc}(A)$ be the infimum of the cycle cost over all admissible policies whose targets lie in $A$. Then every admissible policy $\pi$ whose targets lie in $A$ has long-run average cost
--
--   $$C(\pi)\ \ge\ \alpha\,C^*_{\rm cyc}(A).$$
--
--   This is Step 1 of the proof of Lemma 1 (Clearing Cycles) in Online Appendix A.3, for targets restricted to $A$ as in the sentence after Lemma 1. Each clearing cycle starts with an empty store and with demands independent of the history at its start, so it costs at least $C^*_{\rm cyc}(A)$ in expectation; the expected number of cycles that start by period $n$ is $1+(n-1)\alpha$, and completing the last one adds a bounded expected cost. With $A=[0,z^*]$ and the newsvendor cap, it gives $C^*\ge\alpha\,C^*_{\rm cyc}$.
--
--   **Formalization Note** Demands are those of a demand environment `S`, numbered from $0$. A policy is a target process adapted to the filtration of `S` (`Policy S`), run from an empty store under the FIFO dynamics of `perishable_inventory_dynamics`, and its targets lie in $A$ at every date and sample point; such targets keep the available stock in $[0,z^*]$. The cycle cost is the lower Lebesgue integral of $\sum_{t<N}c_t$, where $c_t$ is `periodCost` and $N$ is `clearingLength (fun k => S.D k ω) (nvTarget μ h p) 0`, the least $N\ge1$ with $D_{N-1}\ge z^*$, or $0$ if there is none. $C^*_{\rm cyc}(A)$ is the infimum over all demand environments for $\mu$ and all such policies on them, $C(\pi)$ is `avgCost S m h p w π.y`, and $\alpha$ is `μ (Set.Ici (nvTarget μ h p))`; all lie in $[0,\infty]$. $A$ need not be measurable.
-- source:
--   M. Hu (2026), A 1.543 Guarantee for Base-Stock Policies in Perishable Inventory Systems, working paper (manuscript of Dec 2026, not yet posted), Online Appendix A.3, proof of Lemma 1 (Clearing Cycles), Step 1, for targets in a set A within [0, z*], as in the sentence after Lemma 1 in Section 3.2.

import Mathlib
import Definitions.hex_66.hex_49.Def_perishable_inventory_onhand
import Definitions.hex_52.hex_87.Def_perishable_inventory_stationary
import Definitions.hex_52.hex_03.Def_perishable_inventory_marks

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology

namespace PerishableInventory

theorem clearing_cycle_lower_bound (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hμ : μ (Set.Iio 0) = 0) (hint : Integrable id μ) (m : ℕ) (hm : 1 ≤ m) (h p w : ℝ)
    (hh : 0 < h) (hp : 0 < p) (hw : 0 ≤ w) (hz : 0 < nvTarget μ h p) (A : Set ℝ)
    (hAz : A ⊆ Set.Icc 0 (nvTarget μ h p)) (S : DemandEnv μ) (π : Policy S)
    (hy : ∀ t ω, π.y t ω ∈ A) :
    μ (Set.Ici (nvTarget μ h p)) *
      ⨅ (S' : DemandEnv μ) (π' : Policy S') (_ : ∀ t ω, π'.y t ω ∈ A),
        ∫⁻ ω, ∑ t ∈ Finset.range (clearingLength (fun k => S'.D k ω) (nvTarget μ h p) 0),
          ENNReal.ofReal (periodCost m h p w (fun k => S'.D k ω) (fun k => π'.y k ω) t) ∂S'.P
      ≤ avgCost S m h p w π.y := by sorry

end PerishableInventory
