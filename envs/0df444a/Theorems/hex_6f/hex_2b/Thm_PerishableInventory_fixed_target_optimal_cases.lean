-- Prove2me | Theorems.hex_6f.hex_2b.Thm_PerishableInventory_fixed_target_optimal_cases
-- name    : PerishableInventory.fixed_target_optimal_cases
-- status  : Proved
-- author  : @Ming Hu
-- created : 2026-12-14T04:07:26.668363+00:00
-- url     : https://prove2.me/theorems/6f2b9318-ffb5-55e6-b033-97eb4d20e112
-- title:
--   Sections 3 and 5: four cases in which one fixed target attains the unrestricted optimum
-- statement:
--   Let daily demands $D_1,D_2,\dots$ be i.i.d. with law $\mu$, nonnegative, with finite mean, let the shelf life be $m\ge1$ and the costs $h>0$, $p>0$, $w\ge0$. Write $g(y)=h\,\mathbb E(y-D)^++p\,\mathbb E(D-y)^+$, $z^*=\inf\{y\ge0:\mathbb P(D\le y)\ge p/(p+h)\}$ for the newsvendor target, $Z=D_1+\dots+D_m$ for demand over one shelf life, $C(s)$ for the long-run average cost of ordering up to $s$ every period, and $C^*$ for the unrestricted optimum. Then:
--
--   1. If $w=0$, then $C(z^*)=C^*$.
--   2. If $z^*=0$, then $C(0)=C^*$.
--   3. If $w\,\mathbb E(z^*-Z)^+=0$, then $C(z^*)=C^*$.
--   4. If $m=1$, let $z_w=\inf\{y\ge0:\mathbb P(D\le y)\ge p/(p+h+w)\}$ and $B_w=(h+w)\,\mathbb E(z_w-D)^++p\,\mathbb E(D-z_w)^+$ be the newsvendor target and the newsvendor cost with overage cost $h+w$. Then $C(z_w)=C^*=B_w$.
--
--   These are the cases in which the paper notes that one fixed target is optimal: $m=1$ and $w=0$ in Section 3, $z^*=0$ in Section 3.2, and $\ell_m(z^*)=w\,\mathbb E(z^*-Z)^+=0$ in Section 5, before the levels of Theorem 4 are placed. In each case the paper's guarantees hold with factor one.
--
--   **Formalization Note** Demands are those of a demand environment `S` (a filtration with each $D_t$ independent of the past), numbered from $0$, so $Z$ is $D_0+\dots+D_{m-1}$; $\mathbb E(z^*-Z)^+$ is computed in `S`, and its value depends only on $\mu$ and $m$. $C(s)$ is `avgCost S m h p w (fun _ _ => s)` and $C^*$ is `optCost μ m h p w`, the infimum over all demand environments and admissible policies; both take values in $[0,\infty]$. Claim 3 includes the case $w=0$. In claim 4, $z_w$ is `nvTarget μ (h + w) p` and $B_w$ is `nvCost μ (h + w) p`, which enters through `ENNReal.ofReal`.
-- source:
--   M. Hu (2026), A 1.543 Guarantee for Base-Stock Policies in Perishable Inventory Systems, working paper (manuscript of Dec 2026, not yet posted), Section 3 (the cases m = 1 and w = 0), Section 3.2 (ordering zero is optimal if z* = 0), and Section 5, Placing and using the levels (the fixed target z* is optimal if z* = 0 or l_m(z*) = 0); see also Online Appendix C.2, Step 1 of the proof of Theorem 4.

import Mathlib
import Definitions.hex_66.hex_49.Def_perishable_inventory_onhand

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology

namespace PerishableInventory

theorem fixed_target_optimal_cases (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hμ : μ (Set.Iio 0) = 0) (hint : Integrable id μ) (m : ℕ) (hm : 1 ≤ m) (h p w : ℝ)
    (hh : 0 < h) (hp : 0 < p) (hw : 0 ≤ w) (S : DemandEnv μ) :
    (w = 0 → avgCost S m h p w (fun _ _ => nvTarget μ h p) = optCost μ m h p w) ∧
    (nvTarget μ h p = 0 → avgCost S m h p w (fun _ _ => 0) = optCost μ m h p w) ∧
    (w * ∫ ω, max 0 (nvTarget μ h p - ∑ j ∈ Finset.range m, S.D j ω) ∂S.P = 0 →
      avgCost S m h p w (fun _ _ => nvTarget μ h p) = optCost μ m h p w) ∧
    (m = 1 → avgCost S m h p w (fun _ _ => nvTarget μ (h + w) p) = optCost μ m h p w ∧
      optCost μ m h p w = ENNReal.ofReal (nvCost μ (h + w) p)) := by sorry

end PerishableInventory
