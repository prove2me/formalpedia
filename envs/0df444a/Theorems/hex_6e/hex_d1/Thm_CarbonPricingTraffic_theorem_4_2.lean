-- Prove2me | Theorems.hex_6e.hex_d1.Thm_CarbonPricingTraffic_theorem_4_2
-- name    : CarbonPricingTraffic.theorem_4_2
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-16T20:26:51.054941+00:00
-- url     : https://prove2.me/theorems/6ed1168f-1979-55a3-9a44-dd000ef246b7
-- title:
--   Theorem 4.2 — explicit prices strictly implementing the relaxed budget (ρ α_j/(1−β_j)·B_j)
-- statement:
--   Assume $\tau$ and $g_j$ have convex potentials $\Phi$ and $\Psi_j$ and every $g_j$ is $(\alpha_j,\beta_j)$-smooth. Let $B\ge0$, let $y\in F$ strictly respect $B$, $U=\sum_jG_j(y)/B_j$ and $\rho>U$. With $D=\max_{x\in F}\langle\tau(y),y-x\rangle$ (an LP value) and $\lambda_j=(D+1)/((\rho-U)\alpha_jB_j)$: $\lambda\ge0$, $\mathrm{WE}(\lambda)$ is nonempty, every $x\in\mathrm{WE}(\lambda)$ satisfies $G_j(x)\le\rho\frac{\alpha_j}{1-\beta_j}B_j$ for all $j$ (so $\lambda$ strictly implements $B'$), and $\mathrm{WE}(\lambda)$ is exactly the set of minimizers over $F$ of the convex function $\Phi+\sum_j\lambda_j\Psi_j$.
--
--   Differences from the source:
--   - generalization: P_i is the set of simple s_i–t_i paths of a directed graph in which t_i is reachable from s_i → P_i is any finite nonempty type of paths per commodity (Inst); reason: Sections 3–4 use only the commodity/path structure; every network with t_i reachable from s_i is such an instance (PANetwork.toInst), so the statement specializes to the source
--   - reading: prices that strictly implement B' can be obtained using linear optimization; a corresponding equilibrium flow can be obtained using convex optimization → the explicit prices λ_j = (D+1)/((ρ−U)α_jB_j), D an LP optimal value, are ≥ 0, WE(λ) ≠ ∅, every x ∈ WE(λ) respects B', and WE(λ) = argmin_F(Φ + Σ_j λ_jΨ_j); reason: this is what the proof (p. 24) establishes
--   - encoding: D = max_{x∈F} ⟨τ(y), y − x⟩ → real sSup of the image of F under the linear map x ↦ ⟨τ(y), y − x⟩; reason: a linear function on the compact nonempty polytope F attains its maximum, so sSup is that maximum
--   - encoding: Φ, Ψ_j : ℝ^P_{≥0} → ℝ differentiable with τ = ∇Φ, g_j = ∇Ψ_j on F → DifferentiableOn on Set.Ici 0 (derivatives within the orthant) and fderivWithin … (Pi.single a 1) = τ x a for x ∈ F (IsConvexPotential N.feasible); reason: derivatives on the closed orthant are within-derivatives, unique there (convex with nonempty interior); same instances
--   - encoding: functions F → ℝ^P (travel times, externalities), continuity on F → total functions Flow → Flow of which only the values on F are used; ContinuousOn … N.feasible; reason: Lean convention; values off F never enter any notion, so the instances are the same
-- source:
--   Griesbach, Harks, Klimm, Markl and Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, Theorem 4.2, p. 24

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model
import Definitions.hex_c5.hex_db.Def_CarbonPricingTraffic_Smoothness
import Definitions.hex_36.hex_c6.Def_CarbonPricingTraffic_Potentials

namespace CarbonPricingTraffic

/-- **Theorem 4.2** (Griesbach, Harks, Klimm, Markl and Warode, Carbon Pricing in Traffic
Networks, arXiv:2508.09280v2, Theorem 4.2, p. 24). Assume `τ` and `g` have convex potentials `Φ`
and `(Ψ_j)_j` and `g_j` is `(α_j, β_j)`-smooth. Let `y` be a feasible flow strictly respecting a
budget `B` and `U = ∑_j G_j(y)/B_j`. Then for any `ρ > U`, prices that strictly implement
`B' = (ρ α_j/(1−β_j) B_j)_j` can be obtained using linear optimization; a corresponding
equilibrium flow can be obtained using convex optimization.

**Formalization Note.** Read as the proof (p. 24) establishes it: with
`D = max_{x ∈ F} ⟨τ(y), y − x⟩` (the optimal value of a linear program over `F`, here `sSup` of the
image of `F`, attained) the prices `λ_j = (D + 1)/((ρ − U) α_j B_j)` are nonnegative, `WE(λ)` is
nonempty, every `x ∈ WE(λ)` respects `B'`, and `WE(λ)` is exactly the set of minimizers over `F` of
the convex function `Φ + ∑_j λ_j Ψ_j`. Potentials as in Definition 4.1; smoothness includes
`g_j(F) ⊆ ℝ^P_{≥0}`. `B` is a budget vector (`B ≥ 0`); strict respect gives `B_j > 0`. -/
theorem theorem_4_2 (N : Inst) {J : Type} [Fintype J] (τ : N.Flow → N.Flow)
    (g : J → N.Flow → N.Flow) (Φ : N.Flow → ℝ) (Ψ : J → N.Flow → ℝ)
    (hΦ : IsConvexPotential N.feasible Φ τ) (hΨ : ∀ j, IsConvexPotential N.feasible (Ψ j) (g j))
    (α β : J → ℝ) (hsmooth : ∀ j, IsSmooth N (g j) (α j) (β j))
    (B : J → ℝ) (hB : ∀ j, 0 ≤ B j) (y : N.Flow) (hy : y ∈ N.feasible)
    (hyB : N.StrictlyRespects g B y) (ρ : ℝ)
    (hρ : ∑ j, Inst.totalExt g j y / B j < ρ) :
    (∀ j, 0 ≤ (sSup ((fun x => ∑ ip, τ y ip * (y ip - x ip)) '' N.feasible) + 1) /
        ((ρ - ∑ k, Inst.totalExt g k y / B k) * α j * B j)) ∧
    (N.WE τ g (fun j => (sSup ((fun x => ∑ ip, τ y ip * (y ip - x ip)) '' N.feasible) + 1) /
        ((ρ - ∑ k, Inst.totalExt g k y / B k) * α j * B j))).Nonempty ∧
    (∀ x ∈ N.WE τ g (fun j => (sSup ((fun x => ∑ ip, τ y ip * (y ip - x ip)) '' N.feasible) + 1) /
        ((ρ - ∑ k, Inst.totalExt g k y / B k) * α j * B j)),
      N.Respects g (fun j => ρ * (α j / (1 - β j)) * B j) x) ∧
    N.WE τ g (fun j => (sSup ((fun x => ∑ ip, τ y ip * (y ip - x ip)) '' N.feasible) + 1) /
        ((ρ - ∑ k, Inst.totalExt g k y / B k) * α j * B j)) =
      {x | x ∈ N.feasible ∧ ∀ z ∈ N.feasible,
        Φ x + ∑ j, (sSup ((fun x => ∑ ip, τ y ip * (y ip - x ip)) '' N.feasible) + 1) /
            ((ρ - ∑ k, Inst.totalExt g k y / B k) * α j * B j) * Ψ j x ≤
          Φ z + ∑ j, (sSup ((fun x => ∑ ip, τ y ip * (y ip - x ip)) '' N.feasible) + 1) /
            ((ρ - ∑ k, Inst.totalExt g k y / B k) * α j * B j) * Ψ j z} := by sorry

end CarbonPricingTraffic
