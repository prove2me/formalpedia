-- Prove2me | Theorems.hex_c5.hex_6a.Thm_CarbonPricingTraffic_corollary_4_3
-- name    : CarbonPricingTraffic.corollary_4_3
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-16T20:26:48.244074+00:00
-- url     : https://prove2.me/theorems/c56ad24a-75eb-58d9-b759-ef8ba29d69cf
-- title:
--   Corollary 4.3 — sums of homogeneous externalities: relaxation factors 1/(1−β(d_j)) and d_j+1 (corrected: exponent (d+1)/d in β(d))
-- statement:
--   Assume $\tau$ is continuous on $F$ and each $g_j$ (nonnegative on $F$) admits a nonempty finite set $K_j\subseteq\mathbb R_{\ge0}$ and, for $\kappa\in K_j$, maps $g^{[\kappa]}_j$ with nonnegative convex potentials $\Psi^{[\kappa]}_j$ positively homogeneous of degree $\kappa+1$, with $g_j=\sum_{\kappa\in K_j}g^{[\kappa]}_j$ on $F$; let $d_j=\max K_j$ and let $B$ be strictly feasible. Then (1) $B'=(B_j/(1-\beta(d_j)))_j$ is implementable, where $\beta(0)=0$ and $\beta(d)=d/(d+1)^{(d+1)/d}$ for $d>0$; (2) if $\tau$ also has a convex potential $\Phi$, then for $B''=((d_j+1)B_j)_j$ and $h_j=(d_j+1)\sum_{\kappa}\Psi^{[\kappa]}_j$, program (P) $\min_F\Phi$ s.t. $h_j\le B''_j$ is feasible, has an optimal solution and a KKT multiplier vector, and for every KKT multiplier vector $\lambda$ every optimal solution lies in $\mathrm{WE}(((d_j+1)\lambda_j)_j)$ and respects $B''$.
--
--   Differences from the source:
--   - generalization: P_i is the set of simple s_i–t_i paths of a directed graph in which t_i is reachable from s_i → P_i is any finite nonempty type of paths per commodity (Inst); reason: Sections 3–4 use only the commodity/path structure; every network with t_i reachable from s_i is such an instance (PANetwork.toInst), so the statement specializes to the source
--   - reading: g_j = Σ_κ g_j^[κ] on F (no sign of g_j stated) → hypothesis hg: g_j(x)_{(i,p)} ≥ 0 for x ∈ F; reason: Section 2's model (p. 9) has externality functions g_{i,p,j} : F → ℝ_{≥0}; only Section 3 announces general g : F → ℝ (p. 10), and Section 4 (p. 18) states no sign, so the model's standing assumption applies; clause 1 applies Theorem 3.4, whose smoothness is defined for maps into ℝ^P_{≥0}
--   - correction: β(d) := d/(d+1)^{d+1/d} for d > 0 (printed, p. 23) → betaFn d = d/(d+1)^{(d+1)/d}; reason: notation: the introduction (p. 7) prints β(d) = d/(d+1)^{(d+1)/d}, and the proof (p. 23) derives β(κ)(κ+1) = κ/(κ+1)^{1/κ}, i.e. β(κ) = κ/(κ+1)^{(κ+1)/κ}; read literally, d/(d+1)^{d+1/d} is a different number for d ≠ 1 (d = 2: 2/3^{5/2} ≈ 0.128 instead of 2/3^{3/2} ≈ 0.385), and the proof's smoothness inequality is established only for the corrected value
--   - reading: 2. an implementing price vector and a corresponding Wardrop equilibrium can be obtained using convex optimization → (P) with h_j = (d_j+1)Ψ_j, Ψ_j = Σ_κ Ψ_j^[κ], for B'' is feasible, has an optimum and a KKT multiplier, and every KKT multiplier λ makes every optimum an equilibrium for ((d_j+1)λ_j) respecting B''; reason: this is what the proof (p. 24, via Theorem 4.1 (iii) and (i)) establishes
--   - reading: g_j^[κ] : ℝ^P_{≥0} → ℝ^P with a nonnegative convex potential Ψ_j^[κ] → IsConvexPotential N.feasible (gradient g_j^[κ] at the points of F), Ψ_j^[κ] ≥ 0 on ℝ^P_{≥0}; reason: Definition 4.1's notion of potential (gradient on F); the proof uses the gradient only at points of F
--   - encoding: Φ, Ψ_j : ℝ^P_{≥0} → ℝ differentiable with τ = ∇Φ, g_j = ∇Ψ_j on F → DifferentiableOn on Set.Ici 0 (derivatives within the orthant) and fderivWithin … (Pi.single a 1) = τ x a for x ∈ F (IsConvexPotential N.feasible); reason: derivatives on the closed orthant are within-derivatives, unique there (convex with nonempty interior); same instances
--   - encoding: optimal value of (P) and inf_{x∈F} L(λ, x) → real sInf of the images (valueP, sInf of lagrangian '' F); reason: under the hypotheses (P) is feasible and Φ, Ψ_j are continuous on the compact F, so both sets are nonempty and compact and sInf is the attained minimum
--   - encoding: functions F → ℝ^P (travel times, externalities), continuity on F → total functions Flow → Flow of which only the values on F are used; ContinuousOn … N.feasible; reason: Lean convention; values off F never enter any notion, so the instances are the same
-- source:
--   Griesbach, Harks, Klimm, Markl and Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, Corollary 4.3, p. 23

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model
import Definitions.hex_36.hex_c6.Def_CarbonPricingTraffic_Potentials

namespace CarbonPricingTraffic

/-- **Corollary 4.3** (Griesbach, Harks, Klimm, Markl and Warode, Carbon Pricing in Traffic
Networks, arXiv:2508.09280v2, Corollary 4.3, p. 23; exponent of `β(d)` corrected). Assume `τ` is
continuous and every `g_j` admits a nonempty finite set `K_j ⊆ ℝ_{≥0}` and, for each `κ ∈ K_j`, a
function `g_j^[κ] : ℝ^P_{≥0} → ℝ^P` with a nonnegative convex potential `Ψ_j^[κ]` that is positively
homogeneous of degree `κ + 1`, such that `g_j = ∑_{κ ∈ K_j} g_j^[κ]` on `F`; set `d_j = max K_j`.
Let `B` be strictly feasible. Then:
1. `B' = (B_j/(1 − β(d_j)))_j` is implementable, where `β(0) = 0` and
`β(d) = d/(d+1)^{(d+1)/d}` for `d > 0`;
2. if, additionally, `τ` has a convex potential, then for `B'' = ((d_j + 1) B_j)_j` an implementing
price vector and a corresponding Wardrop equilibrium can be obtained using convex optimization.

**Formalization Note.** Externalities are nonnegative on `F` (Section 2). Potentials as in
Definition 4.1 (gradient `g_j^[κ]` at the points of `F`; convex, nonnegative and homogeneous on
`ℝ^P_{≥0}`). Clause 2 is read as the proof (p. 24) establishes it: with
`h_j = (d_j+1) ∑_κ Ψ_j^[κ]` (Theorem 4.1 with `α_j = d_j + 1`, `β_j = 0`, `Ψ_j = ∑_κ Ψ_j^[κ]`) program
(P) for `B''` is feasible, has an optimal solution and a KKT multiplier vector, and for every KKT
multiplier vector `λ` every optimal solution is in `WE(((d_j+1) λ_j)_j)` and respects `B''`. -/
theorem corollary_4_3 (N : Inst) {J : Type} [Fintype J] (τ : N.Flow → N.Flow)
    (hτ : ContinuousOn τ N.feasible) (g : J → N.Flow → N.Flow)
    (hg : ∀ j, ∀ x ∈ N.feasible, ∀ ip, 0 ≤ g j x ip)
    (K : J → Finset ℝ) (hK : ∀ j, (K j).Nonempty) (hK0 : ∀ j, ∀ κ ∈ K j, 0 ≤ κ)
    (gk : J → ℝ → N.Flow → N.Flow) (Ψk : J → ℝ → N.Flow → ℝ)
    (hpot : ∀ j, ∀ κ ∈ K j, IsConvexPotential N.feasible (Ψk j κ) (gk j κ))
    (hnonneg : ∀ j, ∀ κ ∈ K j, ∀ x ∈ Set.Ici (0 : N.Flow), 0 ≤ Ψk j κ x)
    (hhom : ∀ j, ∀ κ ∈ K j, PosHomogeneous (Ψk j κ) (κ + 1))
    (hsum : ∀ j, ∀ x ∈ N.feasible, g j x = ∑ κ ∈ K j, gk j κ x)
    (B : J → ℝ) (hB : N.StrictlyFeasible g B) :
    N.BudgetImplementable τ g (fun j => B j / (1 - betaFn ((K j).max' (hK j)))) ∧
    ∀ Φ : N.Flow → ℝ, IsConvexPotential N.feasible Φ τ →
      (N.feasibleP (fun j x => ((K j).max' (hK j) + 1) * ∑ κ ∈ K j, Ψk j κ x)
          (fun j => ((K j).max' (hK j) + 1) * B j)).Nonempty ∧
      (∃ x, N.IsOptimalP Φ (fun j x => ((K j).max' (hK j) + 1) * ∑ κ ∈ K j, Ψk j κ x)
          (fun j => ((K j).max' (hK j) + 1) * B j) x) ∧
      (∃ price, N.IsKKTMultiplier Φ (fun j x => ((K j).max' (hK j) + 1) * ∑ κ ∈ K j, Ψk j κ x)
          (fun j => ((K j).max' (hK j) + 1) * B j) price) ∧
      ∀ price, N.IsKKTMultiplier Φ (fun j x => ((K j).max' (hK j) + 1) * ∑ κ ∈ K j, Ψk j κ x)
          (fun j => ((K j).max' (hK j) + 1) * B j) price →
        ∀ x, N.IsOptimalP Φ (fun j x => ((K j).max' (hK j) + 1) * ∑ κ ∈ K j, Ψk j κ x)
            (fun j => ((K j).max' (hK j) + 1) * B j) x →
          x ∈ N.WE τ g (fun j => ((K j).max' (hK j) + 1) * price j) ∧
            N.Respects g (fun j => ((K j).max' (hK j) + 1) * B j) x := by sorry

end CarbonPricingTraffic
