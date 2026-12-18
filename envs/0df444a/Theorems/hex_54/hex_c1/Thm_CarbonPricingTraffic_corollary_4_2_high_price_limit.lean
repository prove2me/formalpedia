-- Prove2me | Theorems.hex_54.hex_c1.Thm_CarbonPricingTraffic_corollary_4_2_high_price_limit
-- name    : CarbonPricingTraffic.corollary_4_2_high_price_limit
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T05:31:22.979215+00:00
-- url     : https://prove2.me/theorems/54c16a23-50e9-52a2-8d8c-b428b493135c
-- title:
--   Homogeneous potentials: $G(x(t))\to\min_F G$ as the price $t\to\infty$
-- statement:
--   Consider a single externality class. Let the travel times $\tau$ have a convex potential $\Phi$, and let the externality $g\ge0$ (on the feasible set $F$) have a convex potential $\Psi$ that is positively homogeneous of degree $\kappa\ge0$, i.e. $\Psi(sx)=s^\kappa\Psi(x)$ for $s>0$ and $x\ge0$. Write $G(x)=\sum_{(i,p)}g_{i,p}(x)\,x_{i,p}$.
--
--   Then high prices drive the total externality of **every** equilibrium to its minimum: for every $\varepsilon>0$ there is $t_0>0$ such that
--   $$
--   G(x)\;\le\;\min_{y\in F}G(y)+\varepsilon\qquad\text{for all } t\ge t_0 \text{ and all } x\in\mathrm{WE}(t).
--   $$
--   Hence $G(x(t))\to B_{\min}=\min_{y\in F}G(y)$ as $t\to\infty$, uniformly over the choice of equilibria.
--
--   This covers the constant externalities of Sections 4.3 and 5, where $\Psi(x)=\langle g,x\rangle$ is homogeneous of degree $1$. It is the continuous counterpart of computing the minimum feasible budget $B_{\min}$ from an equilibrium at a sufficiently high price, as in the proof of Theorem 5.3.
-- source:
--   Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, proof of Theorem 4.2 (p. 24) with the smoothness step in the proof of Corollary 4.2 (p. 22); cf. the B_min computation in the proof of Theorem 5.3 (p. 35)

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model
import Definitions.hex_36.hex_c6.Def_CarbonPricingTraffic_Potentials
import Definitions.hex_c5.hex_db.Def_CarbonPricingTraffic_Smoothness

namespace CarbonPricingTraffic

/-- **Homogeneous potentials: high prices drive the externality to its minimum** (Griesbach, Harks,
Klimm, Markl and Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, proof of Theorem 4.2,
p. 24, with the smoothness step of the proof of Corollary 4.2, p. 22; cf. the computation of the
minimum feasible budget `B_min` "by computing an equilibrium for any price higher than ..." in the
proof of Theorem 5.3, p. 35). Let `τ` have a convex potential `Φ`, and let the single externality
`g ≥ 0` (on `F`) have a convex potential `Ψ` positively homogeneous of degree `κ ≥ 0`. Then for every
`ε > 0` there is `t₀ > 0` such that every `x ∈ WE(t)` with `t ≥ t₀` satisfies `G(x) ≤ G(y) + ε` for
all feasible `y`; i.e. `G(x(t)) → min_{y ∈ F} G(y)` as `t → ∞`. -/
theorem corollary_4_2_high_price_limit (N : Inst) (τ : N.Flow → N.Flow) (Φ : N.Flow → ℝ)
    (hΦ : IsConvexPotential N.feasible Φ τ) (g : N.Flow → N.Flow)
    (hg : ∀ x ∈ N.feasible, ∀ ip, 0 ≤ g x ip) (Ψ : N.Flow → ℝ) (κ : ℝ) (hκ : 0 ≤ κ)
    (hΨ : IsConvexPotential N.feasible Ψ g) (hhom : PosHomogeneous Ψ κ) :
    ∀ ε : ℝ, 0 < ε → ∃ t₀ : ℝ, 0 < t₀ ∧ ∀ t : ℝ, t₀ ≤ t →
      ∀ x ∈ N.WE τ (fun (_ : Unit) => g) (fun _ => t), ∀ y ∈ N.feasible,
        Inst.totalExt (fun (_ : Unit) => g) () x ≤ Inst.totalExt (fun (_ : Unit) => g) () y + ε := by sorry

end CarbonPricingTraffic
