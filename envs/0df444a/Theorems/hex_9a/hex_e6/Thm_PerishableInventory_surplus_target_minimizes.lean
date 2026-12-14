-- Prove2me | Theorems.hex_9a.hex_e6.Thm_PerishableInventory_surplus_target_minimizes
-- name    : PerishableInventory.surplus_target_minimizes
-- status  : Proved
-- author  : @Ming Hu
-- created : 2026-12-14T04:07:22.980724+00:00
-- url     : https://prove2.me/theorems/9ae6e3a8-7614-521c-82ea-47bacf7f10fe
-- title:
--   Eq. (9) and Proposition 4: the surplus-weighted targets are the smallest minimizers of their daily costs
-- statement:
--   Let daily demands $D_1,D_2,\dots$ be i.i.d. with law $\mu$, nonnegative, with finite mean and distribution function $F$, let the shelf life be $m\ge1$, let $h>0$ and $p>0$, and let $c\ge0$ be a weight. Write $g(y)=h\,\mathbb E(y-D)^++p\,\mathbb E(D-y)^+$, $z^*=\inf\{y\ge0:F(y)\ge p/(p+h)\}$ for the newsvendor target, and $Z=D_1+\dots+D_m$ for demand over one shelf life, and let
--
--   $$s_0=\inf\{s\ge0:(p+h)F(s)+c\,\mathbb P(Z\le s)\ge p\}.$$
--
--   Then:
--
--   1. $0\le s_0\le z^*$.
--   2. $s_0$ minimizes $g(s)+c\,\mathbb E(s-Z)^+$ over $s\ge0$.
--   3. Every minimizer $s\ge0$ satisfies $s\ge s_0$, so $s_0$ is the smallest minimizer.
--   4. If $m=1$, then $s_0=\inf\{y\ge0:F(y)\ge p/(p+h+c)\}$, the newsvendor target with overage cost $h+c$.
--
--   With $c=\lambda_mw$, where $\lambda_m=(1-\rho)/(1-\rho^m)$ and $\rho=p/(p+h)$, $s_0$ is the adjusted target $s_{\rm adj}$ of eq. (9), and the claims are the statements around it: $s_{\rm adj}$ is the smallest minimizer of $g(s)+\lambda_mw\,\mathbb E(s-Z)^+$, never exceeds $z^*$, and, as $\lambda_1=1$, reduces to the newsvendor quantile with overage cost $h+w$ for $m=1$. With $c=w$, claims 2 and 3 are the equivalence of the two definitions of $s_0$ in Proposition 4.
--
--   **Formalization Note** The weight $c$ is general, which covers both targets. $s_0$ is passed with its defining equation, an `sInf`; the set is nonempty because it contains $z^*$. $\mathbb P(Z\le s)$ and $\mathbb E(s-Z)^+$ are computed from the demands $D_0,\dots,D_{m-1}$ of a demand environment `S` (periods are numbered from $0$), and their values depend only on $\mu$ and $m$. $g$ is `mismatch μ h p`, and the newsvendor target with overage cost $h+c$ is `nvTarget μ (h + c) p`.
-- source:
--   M. Hu (2026), A 1.543 Guarantee for Base-Stock Policies in Perishable Inventory Systems, working paper (manuscript of Dec 2026, not yet posted), Section 4.2, eq. (9) and the sentences around it (the adjusted target is the smallest minimizer, never exceeds z*, and reduces to the newsvendor quantile with overage cost h + w for m = 1); Section 4.4, Proposition 4 (A Daily Cost Bound for a Fixed Target), the definition of s_0.

import Mathlib
import Definitions.hex_66.hex_49.Def_perishable_inventory_onhand

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology

namespace PerishableInventory

theorem surplus_target_minimizes (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hμ : μ (Set.Iio 0) = 0) (hint : Integrable id μ) (m : ℕ) (hm : 1 ≤ m) (h p c : ℝ)
    (hh : 0 < h) (hp : 0 < p) (hc : 0 ≤ c) (S : DemandEnv μ) (s₀ : ℝ)
    (hs₀ : s₀ = sInf {s : ℝ | 0 ≤ s ∧ p ≤ (p + h) * (μ (Set.Iic s)).toReal +
      c * (S.P {ω | ∑ j ∈ Finset.range m, S.D j ω ≤ s}).toReal}) :
    s₀ ∈ Set.Icc 0 (nvTarget μ h p) ∧
    (∀ s, 0 ≤ s → mismatch μ h p s₀ + c * ∫ ω, max 0 (s₀ - ∑ j ∈ Finset.range m, S.D j ω) ∂S.P ≤
        mismatch μ h p s + c * ∫ ω, max 0 (s - ∑ j ∈ Finset.range m, S.D j ω) ∂S.P) ∧
    (∀ s, 0 ≤ s → mismatch μ h p s + c * ∫ ω, max 0 (s - ∑ j ∈ Finset.range m, S.D j ω) ∂S.P ≤
        mismatch μ h p s₀ + c * ∫ ω, max 0 (s₀ - ∑ j ∈ Finset.range m, S.D j ω) ∂S.P → s₀ ≤ s) ∧
    (m = 1 → s₀ = nvTarget μ (h + c) p) := by sorry

end PerishableInventory
