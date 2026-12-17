-- Prove2me | Theorems.hex_59.hex_a6.Thm_CarbonPricingTraffic_corollary_4_2
-- name    : CarbonPricingTraffic.corollary_4_2
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-16T20:26:48.233216+00:00
-- url     : https://prove2.me/theorems/59a6ff00-8ad3-5ed2-8126-5ee38d2912e6
-- title:
--   Corollary 4.2 — homogeneous convex externality potentials: strictly feasible budgets are implementable, by convex optimization if τ has a convex potential
-- statement:
--   Assume $\tau$ is continuous on $F$ and each $g_j$ (nonnegative on $F$) has a convex potential $\Psi_j$ that is positively homogeneous of degree $\kappa_j\ge0$. Then (1) every strictly feasible budget vector is implementable; (2) if $\tau$ also has a convex potential $\Phi$, then for every strictly feasible $B$, with $\alpha_j=\kappa_j,\beta_j=0$ if $\kappa_j>0$ and $\alpha_j=1,\beta_j=-\Psi_j(0)$ if $\kappa_j=0$: $\alpha_j\Psi_j+\beta_j=G_j$ on $F$, program (P) is feasible, has an optimal solution and a KKT multiplier vector, and for every KKT multiplier vector $\lambda$ every optimal solution of (P) lies in $\mathrm{WE}((\alpha_j\lambda_j)_j)$ and respects $B$.
--
--   Differences from the source:
--   - generalization: P_i is the set of simple s_i–t_i paths of a directed graph in which t_i is reachable from s_i → P_i is any finite nonempty type of paths per commodity (Inst); reason: Sections 3–4 use only the commodity/path structure; every network with t_i reachable from s_i is such an instance (PANetwork.toInst), so the statement specializes to the source
--   - reading: each g_j has a convex homogeneous potential Ψ_j (no sign stated) → hypothesis hg: g_j(x)_{(i,p)} ≥ 0 for x ∈ F; reason: Section 2's model (p. 9) has externality functions g_{i,p,j} : F → ℝ_{≥0}; only Section 3 announces general g : F → ℝ (p. 10), and Section 4 (p. 18) states no sign, so the model's standing assumption applies; the proof of clause 1 uses it (⟨g_j(x), x⟩ ≥ 0, and smoothness in Theorem 3.4 is defined for maps into ℝ^P_{≥0})
--   - reading: 2. an implementing price vector and a corresponding equilibrium can be computed using convex optimization → with the proof's α_j, β_j: α_jΨ_j + β_j = G_j on F, (P) feasible, an optimum and a KKT multiplier exist, and every KKT multiplier λ makes every optimum an equilibrium for (α_jλ_j) respecting B; reason: this is what the proof (p. 23, via Theorem 4.1 (iii) and (i)) establishes; 'computed by convex optimization' has no further formal content
--   - reading: g_j has a convex potential Ψ_j which is homogeneous (of degree κ_j ≥ 0) → Ψ_j convex potential of g_j, positively homogeneous of degree κ_j on ℝ^P_{≥0}; reason: the proof uses κ_jΨ_j(x) = ⟨g_j(x), x⟩ and Ψ_j(x/2) = 2^{−κ_j}Ψ_j(x), i.e. positive homogeneity of Ψ_j of degree κ_j (p. 21)
--   - encoding: Φ, Ψ_j : ℝ^P_{≥0} → ℝ differentiable with τ = ∇Φ, g_j = ∇Ψ_j on F → DifferentiableOn on Set.Ici 0 (derivatives within the orthant) and fderivWithin … (Pi.single a 1) = τ x a for x ∈ F (IsConvexPotential N.feasible); reason: derivatives on the closed orthant are within-derivatives, unique there (convex with nonempty interior); same instances
--   - encoding: optimal value of (P) and inf_{x∈F} L(λ, x) → real sInf of the images (valueP, sInf of lagrangian '' F); reason: under the hypotheses (P) is feasible and Φ, Ψ_j are continuous on the compact F, so both sets are nonempty and compact and sInf is the attained minimum
--   - encoding: functions F → ℝ^P (travel times, externalities), continuity on F → total functions Flow → Flow of which only the values on F are used; ContinuousOn … N.feasible; reason: Lean convention; values off F never enter any notion, so the instances are the same
-- source:
--   Griesbach, Harks, Klimm, Markl and Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, Corollary 4.2, p. 22

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model
import Definitions.hex_36.hex_c6.Def_CarbonPricingTraffic_Potentials

namespace CarbonPricingTraffic

/-- **Corollary 4.2** (Griesbach, Harks, Klimm, Markl and Warode, Carbon Pricing in Traffic
Networks, arXiv:2508.09280v2, Corollary 4.2, p. 22). Assume `τ` is continuous and every `g_j` has a
convex potential `Ψ_j` which is homogeneous of degree `κ_j ≥ 0`. Then:
1. every strictly feasible budget vector is implementable;
2. if, additionally, `τ` has a convex potential, an implementing price vector and a corresponding
equilibrium can be computed using convex optimization.

**Formalization Note.** Externalities are nonnegative on `F` (Section 2); continuity of `τ` is on
`F`. Homogeneity of `Ψ_j` is positive homogeneity on `ℝ^P_{≥0}` (p. 21). Clause 2 is read as the
proof (p. 23) establishes it: with `α_j = κ_j`, `β_j = 0` if `κ_j > 0` and `α_j = 1`,
`β_j = −Ψ_j(0)` if `κ_j = 0`, the constraint functions `h_j = α_j Ψ_j + β_j` agree with `G_j` on
`F`, program (P) for any strictly feasible `B` is feasible, has an optimal solution and a KKT
multiplier vector, and for every KKT multiplier vector `λ` the prices `(α_j λ_j)_j` make every
optimal solution of (P) a Wardrop equilibrium respecting `B` (Theorem 4.1). -/
theorem corollary_4_2 (N : Inst) {J : Type} [Fintype J] (τ : N.Flow → N.Flow)
    (hτ : ContinuousOn τ N.feasible) (g : J → N.Flow → N.Flow)
    (hg : ∀ j, ∀ x ∈ N.feasible, ∀ ip, 0 ≤ g j x ip)
    (Ψ : J → N.Flow → ℝ) (κ : J → ℝ) (hκ : ∀ j, 0 ≤ κ j)
    (hΨ : ∀ j, IsConvexPotential N.feasible (Ψ j) (g j)) (hhom : ∀ j, PosHomogeneous (Ψ j) (κ j)) :
    (∀ B : J → ℝ, N.StrictlyFeasible g B → N.BudgetImplementable τ g B) ∧
    ∀ Φ : N.Flow → ℝ, IsConvexPotential N.feasible Φ τ → ∀ B : J → ℝ, N.StrictlyFeasible g B →
      (∀ j, ∀ x ∈ N.feasible,
        (if 0 < κ j then κ j else 1) * Ψ j x + (if 0 < κ j then 0 else -Ψ j 0) =
          Inst.totalExt g j x) ∧
      (N.feasibleP (fun j x => (if 0 < κ j then κ j else 1) * Ψ j x +
          (if 0 < κ j then 0 else -Ψ j 0)) B).Nonempty ∧
      (∃ x, N.IsOptimalP Φ (fun j x => (if 0 < κ j then κ j else 1) * Ψ j x +
          (if 0 < κ j then 0 else -Ψ j 0)) B x) ∧
      (∃ price, N.IsKKTMultiplier Φ (fun j x => (if 0 < κ j then κ j else 1) * Ψ j x +
          (if 0 < κ j then 0 else -Ψ j 0)) B price) ∧
      ∀ price, N.IsKKTMultiplier Φ (fun j x => (if 0 < κ j then κ j else 1) * Ψ j x +
          (if 0 < κ j then 0 else -Ψ j 0)) B price →
        ∀ x, N.IsOptimalP Φ (fun j x => (if 0 < κ j then κ j else 1) * Ψ j x +
            (if 0 < κ j then 0 else -Ψ j 0)) B x →
          x ∈ N.WE τ g (fun j => (if 0 < κ j then κ j else 1) * price j) ∧
            N.Respects g B x := by sorry

end CarbonPricingTraffic
