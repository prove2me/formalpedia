-- Prove2me | Theorems.hex_b2.hex_f5.Thm_CarbonPricingTraffic_section_1_multi_pollutant_proportional_reduction
-- name    : CarbonPricingTraffic.section_1_multi_pollutant_proportional_reduction
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T20:58:21.504025+00:00
-- url     : https://prove2.me/theorems/b2f59fd3-068a-5547-9e69-ee429de94b92
-- title:
--   Proportional emission profiles: several pollutant prices act as one aggregate price
-- statement:
--   This result shows that pricing several pollutants separately gains nothing when all pollutants are emitted in fixed proportions to one another.
--
--   Let $F$ be the set of feasible flows of a routing instance with travel times $\tau$. Let $J$ be a finite set of pollutants, and suppose every pollutant follows a single emission profile $g \in \mathbb{R}^P$ up to a factor $a_j$:
--   $$
--   g_{j,p} = a_j\, g_p \qquad (j \in J,\ p \in P).
--   $$
--   For a price vector $\lambda \in \mathbb{R}^J$, let $\mathrm{WE}(\lambda)$ be the Wardrop equilibria of the costs $c^\lambda_p(x) = \tau_p(x) + \sum_j \lambda_j g_{j,p}$. For a scalar price $t$, let $\mathrm{WE}_1(t)$ be the Wardrop equilibria of $\tau_p(x) + t\, g_p$. Write $G(x) = \sum_p g_p x_p$ and $G_j(x) = \sum_p g_{j,p} x_p$.
--
--   1. Only the aggregate price matters:
--   $$
--   \mathrm{WE}(\lambda) = \mathrm{WE}_1\Bigl(\sum_{j} a_j \lambda_j\Bigr) \qquad \text{for every } \lambda \in \mathbb{R}^J .
--   $$
--   2. The emissions are proportional: $G_j(x) = a_j\, G(x)$ for every flow $x$ and every $j$.
--   3. Assume in addition that $\tau$ is continuous and strictly monotone on $F$, that $a_j > 0$ for all $j$, and that some price vector $\lambda^0 \ge 0$ strictly implements the budget $B \in \mathbb{R}^J$, meaning every equilibrium in $\mathrm{WE}(\lambda^0)$ respects $B$. Then there is a threshold $t^* \ge 0$ such that, for all $\lambda \ge 0$,
--   $$
--   \bigl(\text{every } x \in \mathrm{WE}(\lambda) \text{ satisfies } G_j(x) \le B_j \text{ for all } j\bigr) \iff \sum_j a_j \lambda_j \ge t^* .
--   $$
--
--   The source suggests separate prices for different exhausts (Section 1, "Pricing multiple pollutants"). This theorem identifies the degenerate case: when the emission profiles are collinear, the set of strictly implementing price vectors is a half-space cut out of the orthant. Its boundary is the single-pollutant minimal price of Lemma 5.6, applied to the tightest budget $\min_j B_j / a_j$. Separate prices only help when the emission profiles of different pollutants are not proportional. The half-plane example [claim_5_1_multi_pollutant_no_least_price](p2m:theorem/078b4b5c-6e77-59d5-ba15-2fad2177a9f7) is a special case.
--
--   **Formalization Note.** Emissions are constant (`Inst.constExt`), and `WE1`, `G1` are the single-class objects. For an empty $J$ the threshold $t^* = 0$ works trivially.
-- source:
--   Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, https://arxiv.org/abs/2508.09280: "Pricing multiple pollutants" (Section 1, p. 4); parametrized costs c^λ and Definition 2.2.4 (p. 9); minimal price of Lemma 5.6 (p. 34). Degenerate case of collinear emission profiles.

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model

namespace CarbonPricingTraffic

/-- **Several pollutants with proportional emission profiles reduce to a single price**
(Griesbach, Harks, Klimm, Markl and Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2:
pricing multiple pollutants, Section 1, p. 4; the parametrized costs `c^λ`, p. 9; strict
implementability, Definition 2.2.4, p. 9; the minimal price of Lemma 5.6, p. 34). Suppose every
pollutant `j` is emitted in proportion to one common profile: `g_{j,p} = a_j g_p`.
1. Travellers see only the aggregate price: `WE(λ) = WE₁(∑_j a_j λ_j)` for every price vector `λ`.
2. `G_j(x) = a_j G(x)`, where `G(x) = ∑_p g_p x_p`.
3. Suppose `τ` is continuous and strictly monotone on `F`, all `a_j > 0`, and some `λ⁰ ≥ 0` strictly
   implements `B`. Then there is a threshold `t* ≥ 0` such that a price vector `λ ≥ 0` strictly
   implements `B` (every equilibrium respects `B`) if and only if `∑_j a_j λ_j ≥ t*`. -/
theorem section_1_multi_pollutant_proportional_reduction (N : Inst) {J : Type} [Fintype J]
    (τ : N.Flow → N.Flow) (g : N.Path → ℝ) (a : J → ℝ) :
    let g0 : J → N.Path → ℝ := fun j ip => a j * g ip
    (∀ l : J → ℝ, N.WE τ (Inst.constExt g0) l = N.WE1 τ g (∑ j, a j * l j)) ∧
    (∀ (j : J) (x : N.Flow), Inst.totalExt (Inst.constExt g0) j x = a j * N.G1 g x) ∧
    (ContinuousOn τ N.feasible →
      (∀ x ∈ N.feasible, ∀ y ∈ N.feasible, x ≠ y →
        0 < ∑ ip, (τ x ip - τ y ip) * (x ip - y ip)) →
      (∀ j, 0 < a j) → ∀ (B l₀ : J → ℝ), (∀ j, 0 ≤ l₀ j) →
      (∀ x ∈ N.WE τ (Inst.constExt g0) l₀, N.Respects (Inst.constExt g0) B x) →
      ∃ ts : ℝ, 0 ≤ ts ∧ ∀ l : J → ℝ, (∀ j, 0 ≤ l j) →
        ((∀ x ∈ N.WE τ (Inst.constExt g0) l, N.Respects (Inst.constExt g0) B x) ↔
          ts ≤ ∑ j, a j * l j)) := by sorry

end CarbonPricingTraffic
