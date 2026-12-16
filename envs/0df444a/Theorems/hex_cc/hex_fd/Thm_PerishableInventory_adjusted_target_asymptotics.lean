-- Prove2me | Theorems.hex_cc.hex_fd.Thm_PerishableInventory_adjusted_target_asymptotics
-- name    : PerishableInventory.adjusted_target_asymptotics
-- status  : Proved
-- author  : @Ming Hu
-- created : 2026-12-14T04:07:24.145882+00:00
-- url     : https://prove2.me/theorems/ccfdd063-711e-5f99-8c8f-e477f515d4f9
-- title:
--   Theorem 2, eq. (11), middle relation: the adjusted target has the same asymptotic worst extra cost as the best fixed target
-- statement:
--   Fix $h>0$, $p>0$ and $w>0$, and let $\rho=p/(p+h)$. For a shelf life $m$ and a demand law, nonnegative and with finite mean, with distribution function $F$, let $Z$ be demand over one shelf life, $\lambda_m=(1-\rho)/(1-\rho^m)$, and
--
--   $$s_{\rm adj}=\inf\{s\ge0:(p+h)F(s)+\lambda_mw\,\mathbb P(Z\le s)\ge p\},$$
--
--   the adjusted target of eq. (10). For each $m$, take the supremum of $C(s_{\rm adj})/C^*-1$ over all such demand laws with $C^*>0$, where $C(s_{\rm adj})$ is the long-run average cost of ordering up to $s_{\rm adj}$ every period and $C^*$ is the unrestricted optimum; the law may depend on $m$. Then, as $m\to\infty$,
--
--   $$\sup_D\left(\frac{C(s_{\rm adj})}{C^*}-1\right)\ \sim\ \frac{w}{mh}\,\rho^m,$$
--
--   that is, the ratio of the two sides tends to one.
--
--   This is the middle relation of eq. (12) in Theorem 2 (Extra Cost as Shelf Life Grows). The adjusted target, which the retailer computes before operations from the distributions of demand over one day and over one shelf life, attains the same sharp asymptote as the best fixed target, whose relation is the item `shelf_life_asymptotics`.
--
--   **Formalization Note** The supremum is `⨆` in $\mathbb R$ over probability measures $\mu$ on $\mathbb R$ with $\mu((-\infty,0))=0$, finite mean and $C^*\ne0$, and over the demand environments `S` for $\mu$, on which $s_{\rm adj}$ and $C(s_{\rm adj})$ are computed; their values depend only on $\mu$ and $m$. The ratio is `(avgCost S m h p w (fun _ _ => s) / optCost μ m h p w).toReal`, with `s` the `sInf` that defines $s_{\rm adj}$, and $\sim$ is `Asymptotics.IsEquivalent atTop`. A measure that fails one of the conditions contributes $0$, the supremum of an empty family in $\mathbb R$; this does not change the supremum, which is nonnegative because $C(s_{\rm adj})\ge C^*$. The ratios are bounded above by $1+\frac{w}{mh}\rho^m$ by eq. (11), so the supremum is finite.
-- source:
--   M. Hu (2026), A 1.543 Guarantee for Base-Stock Policies in Perishable Inventory Systems, working paper, arXiv:2612.23335 (https://arxiv.org/abs/2612.23335), Section 4.2, Theorem 2 (Extra Cost as Shelf Life Grows), eq. (12), middle relation, p. 13; proof in Online Appendix B.3, last sentence of the proof of Theorem 2, p. ec19.

import Mathlib
import Definitions.hex_66.hex_49.Def_perishable_inventory_onhand

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology

namespace PerishableInventory

theorem adjusted_target_asymptotics (h p w : ℝ) (hh : 0 < h) (hp : 0 < p) (hw : 0 < w) :
    Asymptotics.IsEquivalent atTop
      (fun m : ℕ => ⨆ (μ : Measure ℝ) (_ : IsProbabilityMeasure μ) (_ : μ (Set.Iio 0) = 0)
        (_ : Integrable id μ) (_ : optCost μ m h p w ≠ 0) (S : DemandEnv μ),
          (avgCost S m h p w (fun _ _ => sInf {s : ℝ | 0 ≤ s ∧ p ≤ (p + h) * (μ (Set.Iic s)).toReal +
              (1 - p / (p + h)) / (1 - (p / (p + h)) ^ m) * w *
                (S.P {ω | ∑ j ∈ Finset.range m, S.D j ω ≤ s}).toReal}) /
            optCost μ m h p w).toReal - 1)
      (fun m : ℕ => w / (m * h) * (p / (p + h)) ^ m) := by sorry

end PerishableInventory
