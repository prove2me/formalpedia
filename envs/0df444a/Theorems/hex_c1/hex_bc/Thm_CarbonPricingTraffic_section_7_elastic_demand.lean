-- Prove2me | Theorems.hex_c1.hex_bc.Thm_CarbonPricingTraffic_section_7_elastic_demand
-- name    : CarbonPricingTraffic.section_7_elastic_demand
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T07:52:48.731531+00:00
-- url     : https://prove2.me/theorems/c1bc1769-7a66-556a-8221-8c9675ee6bd2
-- title:
--   Elastic demand via an outside option: every budget is implementable
-- statement:
--   Let $N$ be a routing instance with commodities $i\in I$, path sets $P_i$ and demands $d_i>0$. Let $\tau$ be road travel times that are continuous on nonnegative road flows, and let $o_i\in\mathbb R$ be a prescribed generalized cost of an outside option (public transport, or forgoing the trip) for commodity $i$. The **elastic instance** $N'$ gives each commodity $i$ the path set $P_i\cup\{\bot\}$ with the same demand $d_i$:
--
--   - a road path $p\in P_i$ costs $\tau_{i,p}(x^{\mathrm{road}})$, where $x^{\mathrm{road}}$ is the restriction of the flow to road paths;
--   - the outside option $\bot$ costs $o_i$.
--
--   Constant externality factors $g^0\ge0$ on road paths are lifted to $N'$ by giving the outside option externality $0$. Then:
--
--   1. every budget vector $B\in\mathbb R^J_{\ge0}$ is implementable in the elastic game;
--   2. for a single externality class, every budget $B\ge0$ is strictly implementable;
--   3. for a single externality class there is a price $t_0\ge0$ such that for every $t\ge t_0$, every Wardrop equilibrium $x$ of the elastic game with respect to $c^t$ has zero road externality:
--   $$G(x)=\sum_{i}\sum_{p\in P_i} g^0_{i,p}\,x_{i,p}=0.$$
--
--   This makes precise the remark in the conclusion of the paper: with an outside option the game keeps the form studied in the paper, so Theorem 3.2 and Corollary 3.1 apply directly. Because the outside option makes the budget $0$ feasible, every nonnegative budget becomes implementable, and a high enough price diverts all polluting road traffic to the outside option.
-- source:
--   Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, Section 7 (Conclusion), p. 40 ('The framework can also be applied to games with elastic road demand by adding, for each commodity, an outside option with a prescribed generalized cost ... our implementability and pricing results continue to apply'); Theorem 3.2 (p. 11) and Corollary 3.1 (p. 13)

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model

namespace CarbonPricingTraffic

/-- **Elastic demand via an outside option** (Griesbach, Harks, Klimm, Markl and Warode, Carbon
Pricing in Traffic Networks, arXiv:2508.09280v2, Section 7 (Conclusion), p. 40: "The framework
can also be applied to games with elastic road demand by adding, for each commodity, an outside
option with a prescribed generalized cost … our implementability and pricing results continue to
apply"). Given an instance `N`, travel times `τ` continuous on nonnegative road flows, outside
option costs `o_i`, and constant externality factors `g0 ≥ 0`, form the elastic instance `N'` in
which commodity `i` chooses between its road paths `some p` (cost `τ_{i,p}` of the road flow,
externality `g0`) and the outside option `none` (cost `o_i`, externality `0`). Then:
1. every budget vector `B ≥ 0` is implementable in the elastic game (Theorem 3.2);
2. for one externality class, every budget `B ≥ 0` is strictly implementable (Corollary 3.1);
3. for one externality class there is a price `t₀ ≥ 0` such that for every `t ≥ t₀` every
   equilibrium of the elastic game has zero road externality. -/
theorem section_7_elastic_demand (N : Inst) {J : Type} [Fintype J] (τ : N.Flow → N.Flow)
    (hτ : ContinuousOn τ {x | ∀ ip, 0 ≤ x ip}) (o : N.I → ℝ) :
    let N' : Inst := { I := N.I, P := fun i => Option (N.P i), d := N.d, d_pos := N.d_pos }
    let road : N'.Flow → N.Flow := fun x ip => x ⟨ip.1, some ip.2⟩
    let τ' : N'.Flow → N'.Flow := fun x ip =>
      Option.elim (ip.2 : Option (N.P ip.1)) (o ip.1) (fun p => τ (road x) ⟨ip.1, p⟩)
    let lift : (N.Path → ℝ) → N'.Path → ℝ := fun g ip =>
      Option.elim (ip.2 : Option (N.P ip.1)) 0 (fun p => g ⟨ip.1, p⟩)
    (∀ (g0 : J → N.Path → ℝ), (∀ j ip, 0 ≤ g0 j ip) → ∀ B : J → ℝ, (∀ j, 0 ≤ B j) →
      N'.BudgetImplementable τ' (Inst.constExt fun j => lift (g0 j)) B) ∧
    ∀ (g0 : N.Path → ℝ), (∀ ip, 0 ≤ g0 ip) →
      (∀ B : Unit → ℝ, (∀ j, 0 ≤ B j) → N'.StrictlyImplementable τ' (N'.single (lift g0)) B) ∧
      ∃ t₀ : ℝ, 0 ≤ t₀ ∧ ∀ t, t₀ ≤ t → ∀ x ∈ N'.WE1 τ' (lift g0) t, N'.G1 (lift g0) x = 0 := by sorry

end CarbonPricingTraffic
