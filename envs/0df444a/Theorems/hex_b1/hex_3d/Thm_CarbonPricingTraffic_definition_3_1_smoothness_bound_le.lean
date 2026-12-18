-- Prove2me | Theorems.hex_b1.hex_3d.Thm_CarbonPricingTraffic_definition_3_1_smoothness_bound_le
-- name    : CarbonPricingTraffic.definition_3_1_smoothness_bound_le
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T02:25:52.704581+00:00
-- url     : https://prove2.me/theorems/b13d8734-72f6-5f19-9722-3295ec510c47
-- title:
--   $R(\mathcal C)\le 1/(1-\beta(\mathcal C))$: Correa et al.'s parameter gives $(1,\beta)$-smoothness
-- statement:
--   Let $\mathcal C$ be a class of functions $c:F\to\mathbb R^{\mathcal P}_{\ge0}$, one family per routing instance. Recall from Definition 3.1 that $c$ is $(\alpha,\beta)$-smooth if $\alpha>0$, $\beta\in[0,1)$ and
--   $$
--   \langle c(x),y\rangle\le\alpha\,\langle c(y),y\rangle+\beta\,\langle c(x),x\rangle\qquad\text{for all }x,y\in F,
--   $$
--   and that
--   $$
--   R(\mathcal C)=\sup_{c\in\mathcal C}\ \inf\Bigl\{\tfrac{\alpha}{1-\beta}:\ c\text{ is }(\alpha,\beta)\text{-smooth}\Bigr\}.
--   $$
--   Suppose $\beta\in[0,1)$ bounds the parameter $\beta(\mathcal C)$ of Correa et al., in the sense that
--   $$
--   \langle c(x)-c(y),\,y\rangle\le\beta\,\langle c(x),x\rangle\qquad\text{for all }c\in\mathcal C,\ x,y\in F .
--   $$
--   Then:
--
--   1. every $c\in\mathcal C$ is $(1,\beta)$-smooth;
--   2. $R(\mathcal C)\le\dfrac{1}{1-\beta}$.
--
--   This is the remark closing the discussion of the price of anarchy on p. 14. It places the smoothness bound $R(\mathcal C)$, which governs the budget scaling factor of Theorem 3.4 and Corollary 3.2, below the classical bound $1/(1-\beta(\mathcal C))$.
--
--   **Formalization Note** $R(\mathcal C)$ is valued in $[0,\infty]$ (`ℝ≥0∞`). The hypothesis is required only for $y\in F$, which is implied by the paper's definition of $\beta(\mathcal C)$ (a supremum over $y\in\mathbb R^{\mathcal P}_{\ge0}$).
-- source:
--   Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, p. 14, paragraph after Definition 3.1 ('Note that all c in C are (1, beta(C))-smooth provided beta(C) < 1, in which case R(C) <= 1/(1-beta(C))')

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model
import Definitions.hex_c5.hex_db.Def_CarbonPricingTraffic_Smoothness

namespace CarbonPricingTraffic

/-- **`R(C) ≤ 1/(1 - β(C))`** (Griesbach, Harks, Klimm, Markl and Warode, Carbon Pricing in Traffic
Networks, arXiv:2508.09280v2, p. 14, last sentence of the paragraph after Definition 3.1). Let `C` be
a class of functions `c : F → ℝ^P_{≥0}` and let `β ∈ [0, 1)` bound the Correa et al. parameter of
`C`, i.e. `⟨c(x) - c(y), y⟩ ≤ β ⟨c(x), x⟩` for all `c ∈ C` and `x, y ∈ F`. Then every `c ∈ C` is
`(1, β)`-smooth, and consequently `R(C) ≤ 1/(1 - β)`. -/
theorem definition_3_1_smoothness_bound_le (C : FunctionClass) (β : ℝ) (hβ0 : 0 ≤ β)
    (hβ1 : β < 1)
    (hnn : ∀ (N : Inst) (c : N.Flow → N.Flow), C N c → ∀ x ∈ N.feasible, ∀ ip, 0 ≤ c x ip)
    (hβ : ∀ (N : Inst) (c : N.Flow → N.Flow), C N c → ∀ x ∈ N.feasible, ∀ y ∈ N.feasible,
      ∑ ip, (c x ip - c y ip) * y ip ≤ β * ∑ ip, c x ip * x ip) :
    (∀ (N : Inst) (c : N.Flow → N.Flow), C N c → IsSmooth N c 1 β) ∧
      smoothnessBound C ≤ ENNReal.ofReal (1 / (1 - β)) := by sorry

end CarbonPricingTraffic
