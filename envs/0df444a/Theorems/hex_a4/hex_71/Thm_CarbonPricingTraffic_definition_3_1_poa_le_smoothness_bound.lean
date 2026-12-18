-- Prove2me | Theorems.hex_a4.hex_71.Thm_CarbonPricingTraffic_definition_3_1_poa_le_smoothness_bound
-- name    : CarbonPricingTraffic.definition_3_1_poa_le_smoothness_bound
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T02:30:22.129487+00:00
-- url     : https://prove2.me/theorems/a4718ef2-931c-5faf-aa0e-d45ef31a8e25
-- title:
--   $R(\mathcal C)$ is an upper bound on the price of anarchy
-- statement:
--   Let $\mathcal C$ be a class of cost functions $c:F\to\mathbb R^{\mathcal P}$, one family per routing instance, and let
--   $$
--   R(\mathcal C)=\sup_{c\in\mathcal C}\ \inf\Bigl\{\tfrac{\alpha}{1-\beta}:\ c\text{ is }(\alpha,\beta)\text{-smooth}\Bigr\}\in[0,\infty]
--   $$
--   be the smoothness bound of p. 14 (with $\inf\emptyset=\infty$). Let $\tau\in\mathcal C$ be the travel time function of some instance, let $x$ be a Wardrop equilibrium with respect to $\tau$, and let $y\in F$ be any feasible flow with $\langle\tau(y),y\rangle>0$. Then
--   $$
--   \langle\tau(x),x\rangle\ \le\ R(\mathcal C)\cdot\langle\tau(y),y\rangle .
--   $$
--   Taking $y$ to be a system optimum, this is the statement that $R(\mathcal C)$ is an upper bound on the price of anarchy of $\mathcal C$, the starting point for the parallel between the price of anarchy and the implementability factor $\sigma(\mathcal C)$ in Section 3.2.
--
--   **Formalization Note** The inequality is stated in $[0,\infty]$, so it holds trivially if $R(\mathcal C)=\infty$. The positivity assumption on $\langle\tau(y),y\rangle$ excludes the degenerate case where both sides would be compared under the convention $\infty\cdot0=0$.
-- source:
--   Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, p. 14, paragraph after Definition 3.1 ('Therefore, R(C) is an upper bound on the PoA')

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model
import Definitions.hex_c5.hex_db.Def_CarbonPricingTraffic_Smoothness

namespace CarbonPricingTraffic

/-- **`R(C)` bounds the price of anarchy** (Griesbach, Harks, Klimm, Markl and Warode, Carbon
Pricing in Traffic Networks, arXiv:2508.09280v2, p. 14, paragraph after Definition 3.1: "Therefore,
`R(C)` is an upper bound on the PoA"). Let `C` be a class of cost functions, `τ ∈ C` a travel time
function of some instance, `x` a Wardrop equilibrium of `τ` and `y` any feasible flow of positive
total travel time. Then `⟨τ(x), x⟩ ≤ R(C) · ⟨τ(y), y⟩` (in `[0, ∞]`). -/
theorem definition_3_1_poa_le_smoothness_bound (C : FunctionClass) (N : Inst)
    (τ : N.Flow → N.Flow) (hC : C N τ) (x : N.Flow) (hx : N.IsWardrop τ x) (y : N.Flow)
    (hy : y ∈ N.feasible) (hpos : 0 < totalTravel τ y) :
    ENNReal.ofReal (totalTravel τ x) ≤ smoothnessBound C * ENNReal.ofReal (totalTravel τ y) := by sorry

end CarbonPricingTraffic
