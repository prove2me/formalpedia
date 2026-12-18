-- Prove2me | Theorems.hex_84.hex_e2.Thm_CarbonPricingTraffic_lemma_4_1_approximate_monotone
-- name    : CarbonPricingTraffic.lemma_4_1_approximate_monotone
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T04:24:44.021525+00:00
-- url     : https://prove2.me/theorems/84e26599-2924-55ba-b983-aed79d59f5ad
-- title:
--   Raising the price increases the total externality by at most a factor $d+1$
-- statement:
--   Consider a traffic network with a single externality class. Let the travel times $\tau$ have a convex potential $\Phi$ and the externality function $g$ have a convex potential $\Psi$ on the set $F$ of feasible flows. Suppose that for some $d\ge0$ every feasible flow satisfies
--   $$
--   \Psi(x)\ \le\ G(x)\ \le\ (d+1)\,\Psi(x),
--   $$
--   where $G(x)=\sum_{(i,p)}g_{i,p}(x)\,x_{i,p}$ is the total externality. This is the sandwich derived in the proof of Corollary 4.3 when $g=\sum_{\kappa\in K}g^{[\kappa]}$ with nonnegative convex potentials $\Psi^{[\kappa]}$, each positively homogeneous of degree $\kappa+1$, and $d=\max K$ (for example, separable polynomial externalities of degree at most $d$).
--
--   Then for prices $0\le\lambda_1<\lambda_2$ and equilibria $x_1\in\mathrm{WE}(\lambda_1)$, $x_2\in\mathrm{WE}(\lambda_2)$,
--   $$
--   G(x_2)\ \le\ (d+1)\,G(x_1).
--   $$
--
--   For non-constant externalities the total externality need not decrease with the price (Example 4.3: affine externalities, $G$ rises from $7$ to $8$). This statement bounds such an increase: raising the price can increase the total externality by at most the factor $d+1$, i.e. at most doubling it for affine externalities.
-- source:
--   Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, Lemma 4.1 (p. 25), sandwich Ψ ≤ G ≤ (d+1)Ψ in the proof of Corollary 4.3 (p. 24), Example 4.3 (p. 26)

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model
import Definitions.hex_36.hex_c6.Def_CarbonPricingTraffic_Potentials

namespace CarbonPricingTraffic

/-- **Approximate monotonicity of the total externality** (Griesbach, Harks, Klimm, Markl and Warode,
Carbon Pricing in Traffic Networks, arXiv:2508.09280v2: combines the exchange argument of Lemma 4.1,
p. 25, with the sandwich `Ψ ≤ G ≤ (d + 1) Ψ` from the proof of Corollary 4.3, p. 24, and quantifies the
failure of monotonicity in Example 4.3, p. 26). Assume `|J| = 1`, `τ` has a convex potential `Φ`, the
externality function `g` has a convex potential `Ψ`, and for some `d ≥ 0` every feasible flow satisfies
`Ψ(x) ≤ G(x) ≤ (d + 1) Ψ(x)` (as for sums of `g^[κ]` with nonnegative convex potentials homogeneous of
degree `κ + 1 ≤ d + 1`). Then for `0 ≤ λ₁ < λ₂`, `x₁ ∈ WE(λ₁)`, `x₂ ∈ WE(λ₂)`:
`G(x₂) ≤ (d + 1) G(x₁)`. -/
theorem lemma_4_1_approximate_monotone (N : Inst) (τ : N.Flow → N.Flow) (Φ : N.Flow → ℝ)
    (hΦ : IsConvexPotential N.feasible Φ τ) (g : N.Flow → N.Flow) (Ψ : N.Flow → ℝ)
    (hΨ : IsConvexPotential N.feasible Ψ g) (d : ℝ) (hd : 0 ≤ d)
    (hsand : ∀ x ∈ N.feasible, Ψ x ≤ Inst.totalExt (fun (_ : Unit) => g) () x ∧
      Inst.totalExt (fun (_ : Unit) => g) () x ≤ (d + 1) * Ψ x)
    (t₁ t₂ : ℝ) (ht₁ : 0 ≤ t₁) (ht : t₁ < t₂) (x₁ x₂ : N.Flow)
    (hx₁ : x₁ ∈ N.WE τ (fun (_ : Unit) => g) (fun _ => t₁))
    (hx₂ : x₂ ∈ N.WE τ (fun (_ : Unit) => g) (fun _ => t₂)) :
    Inst.totalExt (fun (_ : Unit) => g) () x₂ ≤ (d + 1) * Inst.totalExt (fun (_ : Unit) => g) () x₁ := by sorry

end CarbonPricingTraffic
