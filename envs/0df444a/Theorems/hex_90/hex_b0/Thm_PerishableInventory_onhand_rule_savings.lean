-- Prove2me | Theorems.hex_90.hex_b0.Thm_PerishableInventory_onhand_rule_savings
-- name    : PerishableInventory.onhand_rule_savings
-- status  : Proved
-- author  : @Ming Hu
-- created : 2026-12-13T21:50:35.739249+00:00
-- url     : https://prove2.me/theorems/90b0c965-d666-5b3d-898b-22431d7cf965
-- title:
--   Proposition 5, Steps 2 and 3: savings of an on-hand rule over a fixed target
-- statement:
--   Let daily demands be i.i.d. with law $\mu$, nonnegative and with finite mean, let the shelf life be $m\ge2$ and the costs $h>0$, $p>0$, $w\ge0$, and let $s\in[0,z^*]$, where $z^*$ is the newsvendor target. Let $\rho:\mathbb R\to\mathbb R$ be a measurable rule with $\rho(x)\in[s,z^*]$ for every $x\ge0$, and let $\pi_\rho$ be the policy that starts from an empty store and, in each period, orders up to $\rho(x)$, where $x$ is the inventory on hand before ordering. Let $\gamma:\mathbb R\to\mathbb R$ be nonnegative and nondecreasing on $[0,\infty)$ with
--
--   $$\gamma(x)\ \le\ L_x(s)-L_x(\rho(x))\qquad\text{for every }x\ge0,$$
--
--   where $L_x(r)=g(r)+w\,\mathbb E(r-T_x)^+$ with $T_x=D_m+\max\{x,D_{1:m-1}\}$ is the score of eq. (16), $g(r)=h\,\mathbb E(r-D)^++p\,\mathbb E(D-r)^+$ and $D_{1:k}=D_1+\dots+D_k$. Then
--
--   $$C(\pi_\rho)+\mathbb P(D_{1:m-1}\ge z^*)\ \mathbb E\,\gamma\big((s-D)^+\big)\ \le\ C(s),$$
--
--   where $C(\pi_\rho)$ is the long-run average cost of $\pi_\rho$ and $C(s)$ that of the fixed target $s$.
--
--   This is the core of Steps 2 and 3 of the proof of Proposition 5 in the source paper. With $s=s_*$, a best fixed target, and $\rho$ one of the rules $\pi_\infty$ or $\pi_K$ of Proposition 5, it turns lower bounds on the score reduction into lower bounds on the saving over the best base stock.
--
--   **Formalization Note** Demands are those of a demand environment, numbered from $0$, so $D_{1:m-1}$ is $D_0+\dots+D_{m-2}$ and $D_m$ is $D_{m-1}$. The policy's targets are `onHandTarget m ρ D` from `perishable_inventory_onhand`, and $L_x$ is `onHandScore`. Average costs take values in $[0,\infty]$, and the saving enters through `ENNReal.ofReal` of the real product. No measurability of $\gamma$ is assumed.
-- source:
--   M. Hu (2026), A 1.543 Guarantee for Base-Stock Policies in Perishable Inventory Systems, working paper, arXiv:2612.23335 (https://arxiv.org/abs/2612.23335), Online Appendix B.7, proof of Proposition 5 (Savings from Using the On-Hand Count), Steps 2 and 3, pp. ec24-ec26.

import Mathlib
import Definitions.hex_66.hex_49.Def_perishable_inventory_onhand

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal

namespace PerishableInventory

theorem onhand_rule_savings (μ : Measure ℝ) [IsProbabilityMeasure μ] (hμ : μ (Set.Iio 0) = 0)
    (hint : Integrable id μ) (m : ℕ) (hm : 2 ≤ m) (h p w : ℝ) (hh : 0 < h) (hp : 0 < p)
    (hw : 0 ≤ w) (S : DemandEnv μ) (sStar : ℝ) (hs : sStar ∈ Set.Icc 0 (nvTarget μ h p))
    (rule : ℝ → ℝ) (hrm : Measurable rule)
    (hrule : ∀ x, 0 ≤ x → rule x ∈ Set.Icc sStar (nvTarget μ h p))
    (γ : ℝ → ℝ) (hγ0 : ∀ x, 0 ≤ x → 0 ≤ γ x) (hγmono : MonotoneOn γ (Set.Ici 0))
    (hγle : ∀ x, 0 ≤ x →
      γ x ≤ onHandScore S m h p w x sStar - onHandScore S m h p w x (rule x)) :
    avgCost S m h p w (fun t ω => onHandTarget m rule (fun i => S.D i ω) t)
      + ENNReal.ofReal ((S.P {ω | nvTarget μ h p ≤ ∑ j ∈ Finset.range (m - 1), S.D j ω}).toReal *
          ∫ y, γ (max 0 (sStar - y)) ∂μ)
      ≤ avgCost S m h p w (fun _ _ => sStar) := by sorry

end PerishableInventory
