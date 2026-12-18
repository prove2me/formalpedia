-- Prove2me | Theorems.hex_73.hex_e9.Thm_CarbonPricingTraffic_example_4_3_potential
-- name    : CarbonPricingTraffic.example_4_3_potential
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T03:53:12.394571+00:00
-- url     : https://prove2.me/theorems/73e9772e-c300-522c-a2ae-6d60cfbedea5
-- title:
--   Example 4.3: the externality potential decreases while the total externality increases
-- statement:
--   Consider the Braess-inspired network of Example 4.3 (Figure 2): nodes $s,v,w,t$, a single commodity with demand $d=2$, and the three $s$–$t$ paths
--
--   * $p_0=(s,v,t)$ (upper), $p_1=(s,w,t)$ (lower), $p_2=(s,v,w,t)$ (zig-zag).
--
--   Edges carry the cost $\tau_e(x_e)+\lambda\, g_e(x_e)$ with $(s,v),(w,t)$: $0+\lambda x_e$; $(v,t),(s,w)$: $0+\lambda\cdot\tfrac52$; $(v,w)$: $\tfrac14+\lambda\cdot0$. Write $x_{sv}=x_{p_0}+x_{p_2}$ and $x_{wt}=x_{p_1}+x_{p_2}$ for the edge loads.
--
--   1. The externality function $g$ has the convex potential
--   $$
--   \Psi(x)=\tfrac12x_{sv}^2+\tfrac12x_{wt}^2+\tfrac52\,(x_{p_0}+x_{p_1}),
--   $$
--   i.e. $\Psi$ is differentiable and convex on the nonnegative orthant and $\nabla\Psi=g$ on feasible flows.
--   2. For prices $0<\lambda_1<\tfrac16$ and $\lambda_2>\tfrac12$ and Wardrop equilibria $x_1\in\mathrm{WE}(\lambda_1)$, $x_2\in\mathrm{WE}(\lambda_2)$,
--   $$
--   \Psi(x_1)=6>4=\Psi(x_2)\qquad\text{while}\qquad G(x_1)=7<8=G(x_2).
--   $$
--
--   Example 4.3 shows that the total externality $G$ can increase with the price when externalities are not constant. This statement makes explicit that the monotone quantity is the externality potential $\Psi$, as predicted by the generalization of Lemma 4.1 to externalities with a convex potential.
-- source:
--   Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, Example 4.3 and Figure 2 (p. 26), with Lemma 4.1 (p. 25)

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model
import Definitions.hex_36.hex_c6.Def_CarbonPricingTraffic_Potentials

namespace CarbonPricingTraffic

/-- **Example 4.3: the externality potential decreases although the total externality increases**
(Griesbach, Harks, Klimm, Markl and Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2,
Example 4.3 and Figure 2, p. 26, read together with Lemma 4.1, p. 25). In the Braess-inspired network
of Example 4.3 the externality function `g` has the convex potential
`Ψ(x) = x_{sv}²/2 + x_{wt}²/2 + (5/2)(x_{vt} + x_{sw})`, where `x_{vt} = x_0` and `x_{sw} = x_1`.
For prices `0 < λ₁ < 1/6` and `λ₂ > 1/2` and equilibria `x₁ ∈ WE(λ₁)`, `x₂ ∈ WE(λ₂)`:
`Ψ(x₂) = 4 < 6 = Ψ(x₁)` while `G(x₁) = 7 < 8 = G(x₂)`. -/
theorem example_4_3_potential :
    let N : Inst := { I := Unit, P := fun _ => Fin 3, d := fun _ => 2, d_pos := fun _ => two_pos }
    -- paths: 0 = upper (s,v,t), 1 = lower (s,w,t), 2 = zig-zag (s,v,w,t)
    let xsv : N.Flow → ℝ := fun x => x ⟨(), 0⟩ + x ⟨(), 2⟩
    let xwt : N.Flow → ℝ := fun x => x ⟨(), 1⟩ + x ⟨(), 2⟩
    let τ : N.Flow → N.Flow := fun _ ip => if (ip.2 : Fin 3) = 2 then 1 / 4 else 0
    let g : Unit → N.Flow → N.Flow := fun _ x ip =>
      if (ip.2 : Fin 3) = 0 then xsv x + 5 / 2 else
        if (ip.2 : Fin 3) = 1 then 5 / 2 + xwt x else xsv x + xwt x
    let Ψ : N.Flow → ℝ := fun x =>
      xsv x ^ 2 / 2 + xwt x ^ 2 / 2 + 5 / 2 * (x ⟨(), 0⟩ + x ⟨(), 1⟩)
    IsConvexPotential N.feasible Ψ (g ()) ∧
      ∀ t₁ t₂ : ℝ, 0 < t₁ → t₁ < 1 / 6 → 1 / 2 < t₂ →
        ∀ x₁ ∈ N.WE τ g (fun _ => t₁), ∀ x₂ ∈ N.WE τ g (fun _ => t₂),
          Ψ x₁ = 6 ∧ Ψ x₂ = 4 ∧ Inst.totalExt g () x₁ = 7 ∧ Inst.totalExt g () x₂ = 8 := by sorry

end CarbonPricingTraffic
