-- Prove2me | Theorems.hex_aa.hex_f7.Thm_CarbonPricingTraffic_claim_3_1_pareto_tight
-- name    : CarbonPricingTraffic.claim_3_1_pareto_tight
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-17T23:20:47.736281+00:00
-- url     : https://prove2.me/theorems/aaf741bb-0389-5e8d-a1e7-7a5557fc0ac0
-- title:
--   Claim 3.1 (proof): Pareto-minimal budgets are tight and LP (1) has feasible set $F^*$
-- statement:
--   Let all externality functions be constant and nonnegative, $g_{i,p,j}(x)=g^0_{j,(i,p)}\ge0$, and let $B$ be a Pareto-minimal budget vector. Then:
--
--   1. every feasible flow $x$ respecting $B$ satisfies $G(x)=B$, i.e. $G_j(x)=B_j$ for all $j\in J$;
--   2. for every feasible flow $u$ respecting $B$, the feasible region of the linear program (1) for $u$,
--   $$
--   \Bigl\{x\in F\ \Big|\ \sum_{(i,p)}g_{i,p,j}(u)\,x_{i,p}\le G_j(u)\ \ \forall j\in J\Bigr\},
--   $$
--   equals $F^*=\{x\in F\mid x\text{ respects }B\}$.
--
--   These are the first two sentences of the proof of Claim 3.1. They show that $u\in\Gamma(u)$ holds exactly when $u$ solves the linear program (1). Together with Theorem 3.1, this identifies the fixed points of $\Gamma$ with the implementable flows respecting $B$.
-- source:
--   Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, proof of Claim 3.1, p. 12

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model

namespace CarbonPricingTraffic

/-- **First step of the proof of Claim 3.1** (Griesbach, Harks, Klimm, Markl and Warode, Carbon
Pricing in Traffic Networks, arXiv:2508.09280v2, p. 12). Let the externalities be constant,
`g_{i,p,j} = g0_{j,(i,p)} ≥ 0`, and let `B` be Pareto-minimal. Then every feasible flow `x`
respecting `B` satisfies `G(x) = B`, and for every such `u` the feasible region of the linear
program (1), `{x ∈ F | ∑ g_{i,p,j}(u) x_{i,p} ≤ G_j(u) ∀ j}`, is exactly
`F* = {x ∈ F | x respects B}`. -/
theorem claim_3_1_pareto_tight (N : Inst) {J : Type} [Fintype J] (g0 : J → N.Path → ℝ)
    (hg0 : ∀ j ip, 0 ≤ g0 j ip) (B : J → ℝ) (hB : N.ParetoMinimal (Inst.constExt g0) B) :
    (∀ x ∈ N.feasible, N.Respects (Inst.constExt g0) B x →
      ∀ j, Inst.totalExt (Inst.constExt g0) j x = B j) ∧
    (∀ u ∈ N.feasible, N.Respects (Inst.constExt g0) B u →
      {x | x ∈ N.feasible ∧ ∀ j, ∑ ip, Inst.constExt g0 j u ip * x ip ≤
          Inst.totalExt (Inst.constExt g0) j u} =
        {x | x ∈ N.feasible ∧ N.Respects (Inst.constExt g0) B x}) := by sorry

end CarbonPricingTraffic
