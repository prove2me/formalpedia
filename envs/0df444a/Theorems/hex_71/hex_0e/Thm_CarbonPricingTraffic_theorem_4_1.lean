-- Prove2me | Theorems.hex_71.hex_0e.Thm_CarbonPricingTraffic_theorem_4_1
-- name    : CarbonPricingTraffic.theorem_4_1
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-16T20:26:31.392545+00:00
-- url     : https://prove2.me/theorems/710e35ec-7fbe-5cbb-9128-c0b15b7ec31f
-- title:
--   Theorem 4.1 — KKT multipliers of the convex program (P) give implementing prices
-- statement:
--   Assume $\tau$ and $g_j$ have convex potentials $\Phi$ and $\Psi_j$ and nonnegative externalities, let $\alpha_j>0$, $\beta_j\in\mathbb R$ with $G_j\le\alpha_j\Psi_j+\beta_j$ on $F$, let $B\ge0$, and let program (P) $\min_{x\in F}\Phi(x)$ s.t. $\alpha_j\Psi_j(x)+\beta_j\le B_j$ be feasible. Then:
--   (i) for every KKT multiplier vector $\lambda$ of (P), an optimal solution exists and every optimal solution lies in $\mathrm{WE}((\alpha_j\lambda_j)_j)$ and respects $B$ (so these prices implement $B$);
--   (ii) for $x^*$ feasible for (P): $x^*$ is optimal and a KKT multiplier vector exists iff $x^*$ minimizes LP (7);
--   (iii) a KKT multiplier vector exists if some $x$ feasible for (P) has $\alpha_j\Psi_j(x)+\beta_j<B_j$ for every $j$ for which $\Psi_j$ is not affine on $\mathbb R^P_{\ge0}$.
--
--   Differences from the source:
--   - generalization: P_i is the set of simple s_i–t_i paths of a directed graph in which t_i is reachable from s_i → P_i is any finite nonempty type of paths per commodity (Inst); reason: Sections 3–4 use only the commodity/path structure; every network with t_i reachable from s_i is such an instance (PANetwork.toInst), so the statement specializes to the source
--   - reading: externality functions g_j with convex potentials Ψ_j (no sign stated in Section 4) → hypothesis hg: g_j(x)_{(i,p)} ≥ 0 for x ∈ F; reason: Section 2's model (p. 9) has externality functions g_{i,p,j} : F → ℝ_{≥0}; only Section 3 announces general g : F → ℝ (p. 10), and Section 4 (p. 18) states no sign, so the model's standing assumption applies
--   - reading: (i) the prices (α_jλ_j) implement every optimal solution of (P), and thus implement B → an optimal solution exists, and every optimal solution is in WE((α_jλ_j)_j) and respects B; reason: 'thus implement B' needs an optimal solution, which the proof obtains from feasibility (continuous Φ on compact F)
--   - reading: Ψ_j is not affine → ¬ IsAffineOnOrthant (Ψ j): not affine on the potentials' domain ℝ^P_{≥0}; reason: literal reading of the domain of Ψ_j (Definition 4.1)
--   - encoding: Φ, Ψ_j : ℝ^P_{≥0} → ℝ differentiable with τ = ∇Φ, g_j = ∇Ψ_j on F → DifferentiableOn on Set.Ici 0 (derivatives within the orthant) and fderivWithin … (Pi.single a 1) = τ x a for x ∈ F (IsConvexPotential N.feasible); reason: derivatives on the closed orthant are within-derivatives, unique there (convex with nonempty interior); same instances
--   - encoding: optimal value of (P) and inf_{x∈F} L(λ, x) → real sInf of the images (valueP, sInf of lagrangian '' F); reason: under the hypotheses (P) is feasible and Φ, Ψ_j are continuous on the compact F, so both sets are nonempty and compact and sInf is the attained minimum
--   - encoding: functions F → ℝ^P (travel times, externalities), continuity on F → total functions Flow → Flow of which only the values on F are used; ContinuousOn … N.feasible; reason: Lean convention; values off F never enter any notion, so the instances are the same
-- source:
--   Griesbach, Harks, Klimm, Markl and Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, Theorem 4.1, p. 19

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model
import Definitions.hex_36.hex_c6.Def_CarbonPricingTraffic_Potentials

namespace CarbonPricingTraffic

/-- **Theorem 4.1** (Griesbach, Harks, Klimm, Markl and Warode, Carbon Pricing in Traffic
Networks, arXiv:2508.09280v2, Theorem 4.1, p. 19). Assume `τ` and `g` have convex potentials `Φ`
and `(Ψ_j)_j`. Let `α_j > 0`, `β_j ∈ ℝ` with `G_j(x) ≤ α_j Ψ_j(x) + β_j` on `F`, and assume program
(P) `min_{x ∈ F} Φ(x)` s.t. `α_j Ψ_j(x) + β_j ≤ B_j` is feasible.
(i) For every KKT multiplier vector `λ` of (P), the prices `(α_j λ_j)_j` implement every optimal
solution of (P), and thus implement `B`.
(ii) For `x*` feasible for (P): `x*` is optimal for (P) and a KKT multiplier vector exists iff
`x*` minimizes LP (7).
(iii) A KKT multiplier vector exists if some `x` feasible for (P) has `α_j Ψ_j(x) + β_j < B_j`
for every `j` for which `Ψ_j` is not affine.

**Formalization Note.** Potentials (`IsConvexPotential N.feasible`): differentiable on
`ℝ^P_{≥0}` (derivatives within the orthant), convex there, with gradient `τ`, resp. `g_j`, at every
`x ∈ F` (Definition 4.1, p. 18–19). Externalities are nonnegative on `F` (Section 2). `B` is a
budget vector (`B ≥ 0`). The constraint functions of (P) are `h_j = α_j Ψ_j + β_j`. In (i), "the
prices implement every optimal solution and thus `B`" is stated as: an optimal solution exists,
and every optimal solution lies in `WE((α_j λ_j)_j)` and respects `B`. "Affine" in (iii) is affine
on the potentials' domain `ℝ^P_{≥0}`. The KKT notion is the paper's (value equality, p. 19). -/
theorem theorem_4_1 (N : Inst) {J : Type} [Fintype J] (τ : N.Flow → N.Flow)
    (g : J → N.Flow → N.Flow) (Φ : N.Flow → ℝ) (Ψ : J → N.Flow → ℝ)
    (hΦ : IsConvexPotential N.feasible Φ τ) (hΨ : ∀ j, IsConvexPotential N.feasible (Ψ j) (g j))
    (hg : ∀ j, ∀ x ∈ N.feasible, ∀ ip, 0 ≤ g j x ip)
    (α β : J → ℝ) (hα : ∀ j, 0 < α j)
    (hG : ∀ j, ∀ x ∈ N.feasible, Inst.totalExt g j x ≤ α j * Ψ j x + β j)
    (B : J → ℝ) (hB : ∀ j, 0 ≤ B j)
    (hP : (N.feasibleP (fun j x => α j * Ψ j x + β j) B).Nonempty) :
    (∀ price : J → ℝ, N.IsKKTMultiplier Φ (fun j x => α j * Ψ j x + β j) B price →
      (∃ x, N.IsOptimalP Φ (fun j x => α j * Ψ j x + β j) B x) ∧
      ∀ x, N.IsOptimalP Φ (fun j x => α j * Ψ j x + β j) B x →
        x ∈ N.WE τ g (fun j => α j * price j) ∧ N.Respects g B x) ∧
    (∀ xs ∈ N.feasibleP (fun j x => α j * Ψ j x + β j) B,
      (N.IsOptimalP Φ (fun j x => α j * Ψ j x + β j) B xs ∧
          ∃ price, N.IsKKTMultiplier Φ (fun j x => α j * Ψ j x + β j) B price) ↔
        N.SolvesLP7 τ g (fun j x => α j * Ψ j x + β j) B xs) ∧
    ((∃ x ∈ N.feasibleP (fun j x => α j * Ψ j x + β j) B,
        ∀ j, ¬ IsAffineOnOrthant (Ψ j) → α j * Ψ j x + β j < B j) →
      ∃ price, N.IsKKTMultiplier Φ (fun j x => α j * Ψ j x + β j) B price) := by sorry

end CarbonPricingTraffic
