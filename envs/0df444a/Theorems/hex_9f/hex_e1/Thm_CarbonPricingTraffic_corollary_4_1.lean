-- Prove2me | Theorems.hex_9f.hex_e1.Thm_CarbonPricingTraffic_corollary_4_1
-- name    : CarbonPricingTraffic.corollary_4_1
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-16T20:26:40.831014+00:00
-- url     : https://prove2.me/theorems/9fe130f9-b1fa-5bf9-b74a-851450f874fe
-- title:
--   Corollary 4.1 — constant externalities, Pareto-minimal B: implementable flows respecting B are exactly the optima of (P)
-- statement:
--   Assume $\tau$ has a convex potential $\Phi$, all externality functions are constant (and nonnegative), and $B$ is Pareto-minimal. Then a feasible flow $x$ is implementable and respects $B$ if and only if it is an optimal solution of (P) for $B$, i.e. of $\min_{x\in F}\Phi(x)$ s.t. $G_j(x)\le B_j$ for all $j$.
--
--   Differences from the source:
--   - generalization: P_i is the set of simple s_i–t_i paths of a directed graph in which t_i is reachable from s_i → P_i is any finite nonempty type of paths per commodity (Inst); reason: Sections 3–4 use only the commodity/path structure; every network with t_i reachable from s_i is such an instance (PANetwork.toInst), so the statement specializes to the source
--   - reading: all externality functions g_{i,p,j} constant (no sign stated) → constant factors g0 j (i,p) ≥ 0 (hg0); reason: Section 2's model (p. 9) has externality functions g_{i,p,j} : F → ℝ_{≥0}; only Section 3 announces general g : F → ℝ (p. 10), and Section 4 (p. 18) states no sign, so the model's standing assumption applies
--   - reading: (P) for B with constant externalities → min_{x∈F} Φ(x) s.t. G_j(x) ≤ B_j (IsOptimalP with h_j = G_j); reason: the paper's instantiation α_jΨ_j + β_j = G_j for constant externalities (p. 20)
--   - encoding: Φ, Ψ_j : ℝ^P_{≥0} → ℝ differentiable with τ = ∇Φ, g_j = ∇Ψ_j on F → DifferentiableOn on Set.Ici 0 (derivatives within the orthant) and fderivWithin … (Pi.single a 1) = τ x a for x ∈ F (IsConvexPotential N.feasible); reason: derivatives on the closed orthant are within-derivatives, unique there (convex with nonempty interior); same instances
--   - encoding: functions F → ℝ^P (travel times, externalities), continuity on F → total functions Flow → Flow of which only the values on F are used; ContinuousOn … N.feasible; reason: Lean convention; values off F never enter any notion, so the instances are the same
-- source:
--   Griesbach, Harks, Klimm, Markl and Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, Corollary 4.1, p. 21

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model
import Definitions.hex_36.hex_c6.Def_CarbonPricingTraffic_Potentials

namespace CarbonPricingTraffic

/-- **Corollary 4.1** (Griesbach, Harks, Klimm, Markl and Warode, Carbon Pricing in Traffic
Networks, arXiv:2508.09280v2, Corollary 4.1, p. 21). Assume `τ` has a convex potential `Φ`, all
externality functions are constant, and `B` is Pareto-minimal. Then a feasible flow is
implementable and respects `B` if and only if it solves (P) for `B`.

**Formalization Note.** For constant externalities (P) is instantiated, as on p. 20, with
`α_j Ψ_j + β_j = G_j`, i.e. `min_{x ∈ F} Φ(x)` s.t. `G_j(x) ≤ B_j`. The constant factors are
nonnegative (Section 2). Convex potential as in Definition 4.1 (`IsConvexPotential N.feasible`). -/
theorem corollary_4_1 (N : Inst) {J : Type} [Fintype J] (τ : N.Flow → N.Flow)
    (Φ : N.Flow → ℝ) (hΦ : IsConvexPotential N.feasible Φ τ)
    (g0 : J → N.Path → ℝ) (hg0 : ∀ j ip, 0 ≤ g0 j ip) (B : J → ℝ)
    (hB : N.ParetoMinimal (Inst.constExt g0) B) :
    ∀ x ∈ N.feasible,
      (N.FlowImplementable τ (Inst.constExt g0) x ∧ N.Respects (Inst.constExt g0) B x) ↔
        N.IsOptimalP Φ (fun j y => Inst.totalExt (Inst.constExt g0) j y) B x := by sorry

end CarbonPricingTraffic
