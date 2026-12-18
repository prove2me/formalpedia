-- Prove2me | Theorems.hex_cd.hex_52.Thm_CarbonPricingTraffic_section_3_2_beta_bound
-- name    : CarbonPricingTraffic.section_3_2_beta_bound
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T06:05:49.01379+00:00
-- url     : https://prove2.me/theorems/cd52cf3c-4082-5556-83c3-c9bb7d22a132
-- title:
--   The parameter $\beta(\mathcal C)$ bounds $R(\mathcal C)$ and $\sigma(\mathcal C)$ by $1/(1-\beta(\mathcal C))$
-- statement:
--   Correa, Schulz and Stier-Moses measure a class $\mathcal C$ of cost functions by
--   $$
--   \beta(\mathcal C)=\sup_{c\in\mathcal C,\ x}\ \max_{y}\ \frac{\langle c(x)-c(y),\,y\rangle}{\langle c(x),x\rangle}.
--   $$
--   Let $\mathcal C$ be a class of continuous functions $c:F\to\mathbb R^P_{\ge0}$, and let $0\le b<1$ be an upper bound for this ratio on feasible flows, i.e.
--   $$
--   \langle c(x)-c(y),\,y\rangle\le b\,\langle c(x),x\rangle\qquad\text{for all } c\in\mathcal C \text{ and all } x,y\in F .
--   $$
--   Then:
--   1. every $c\in\mathcal C$ is $(1,b)$-smooth;
--   2. $\sigma(\mathcal C)\le R(\mathcal C)\le\dfrac1{1-b}$.
--
--   This makes precise the remark in Section 3.2 that all $c\in\mathcal C$ are $(1,\beta(\mathcal C))$-smooth when $\beta(\mathcal C)<1$, so that $R(\mathcal C)\le1/(1-\beta(\mathcal C))$. Combined with Corollary 3.2, scaling strictly feasible budgets by $1/(1-\beta(\mathcal C))$ always suffices for implementability.
-- source:
--   Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, Section 3.2 (p. 14: definition of beta(C) and the remark R(C) <= 1/(1-beta(C))) and Corollary 3.2 (p. 16)

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model
import Definitions.hex_36.hex_c6.Def_CarbonPricingTraffic_Potentials
import Definitions.hex_c5.hex_db.Def_CarbonPricingTraffic_Smoothness

namespace CarbonPricingTraffic

/-- **The Correa–Schulz–Stier-Moses parameter `β(C)` bounds `R(C)` and `σ(C)`** (Griesbach, Harks,
Klimm, Markl and Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, Section 3.2, p. 14:
"all `c ∈ C` are `(1, β(C))`-smooth provided `β(C) < 1`, in which case `R(C) ≤ 1/(1 − β(C))`", and
Corollary 3.2, p. 16). Let `C` be a class of continuous functions `c : F → ℝ^P_{≥0}` and let
`0 ≤ b < 1` bound the ratio in the definition of `β(C)`, i.e.
`⟨c(x) − c(y), y⟩ ≤ b ⟨c(x), x⟩` for all `c ∈ C` and all `x, y ∈ F`. Then every `c ∈ C` is
`(1, b)`-smooth, and `σ(C) ≤ R(C) ≤ 1/(1 − b)`. -/
theorem section_3_2_beta_bound (C : FunctionClass) (hC : IsContinuousClass C) (b : ℝ)
    (hb0 : 0 ≤ b) (hb1 : b < 1)
    (hβ : ∀ (N : Inst) (c : N.Flow → N.Flow), C N c → ∀ x ∈ N.feasible, ∀ y ∈ N.feasible,
      ∑ ip, (c x ip - c y ip) * y ip ≤ b * ∑ ip, c x ip * x ip) :
    (∀ (N : Inst) (c : N.Flow → N.Flow), C N c → IsSmooth N c 1 b) ∧
      implementabilityFactor C ≤ smoothnessBound C ∧
      smoothnessBound C ≤ ENNReal.ofReal (1 / (1 - b)) := by sorry

end CarbonPricingTraffic
