-- Prove2me | Theorems.hex_cf.hex_2d.Thm_CarbonPricingTraffic_example_4_3_externality_at_most_doubles
-- name    : CarbonPricingTraffic.example_4_3_externality_at_most_doubles
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T04:28:23.005482+00:00
-- url     : https://prove2.me/theorems/cf2d6e29-38ef-5efc-b3b6-05232ee9c5de
-- title:
--   Example 4.3: raising the price at most doubles the total externality
-- statement:
--   Consider the Braess-inspired network of Example 4.3 (Figure 2): nodes $s,v,w,t$, a single commodity with demand $2$, paths $p_0=(s,v,t)$, $p_1=(s,w,t)$, $p_2=(s,v,w,t)$, and edge costs $\tau_e+\lambda g_e$ with $(s,v),(w,t)$: $0+\lambda x_e$; $(v,t),(s,w)$: $0+\lambda\cdot\tfrac52$; $(v,w)$: $\tfrac14+\lambda\cdot0$. Write $x_{sv}=x_{p_0}+x_{p_2}$, $x_{wt}=x_{p_1}+x_{p_2}$, let $G$ be the total externality and
--   $$
--   \Psi(x)=\tfrac12x_{sv}^2+\tfrac12x_{wt}^2+\tfrac52(x_{p_0}+x_{p_1}).
--   $$
--
--   1. Every nonnegative flow satisfies $\Psi(x)\le G(x)\le2\,\Psi(x)$; in fact $G(x)=x_{sv}^2+x_{wt}^2+\tfrac52(x_{p_0}+x_{p_1})$.
--   2. For all prices $0\le\lambda_1<\lambda_2$ and equilibria $x_1\in\mathrm{WE}(\lambda_1)$, $x_2\in\mathrm{WE}(\lambda_2)$,
--   $$
--   G(x_2)\ \le\ 2\,G(x_1).
--   $$
--
--   Example 4.3 shows that the total externality in this network increases with the price (from $7$ to $8$). Item 2 shows that across all prices, not only the two regimes computed in the source, the increase is at most by the factor $2=d+1$ for these affine externalities.
-- source:
--   Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, Example 4.3 and Figure 2 (p. 26), with Lemma 4.1 (p. 25) and the sandwich in the proof of Corollary 4.3 (p. 24)

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model
import Definitions.hex_36.hex_c6.Def_CarbonPricingTraffic_Potentials

namespace CarbonPricingTraffic

/-- **Example 4.3: the total externality at most doubles when the price rises** (Griesbach, Harks,
Klimm, Markl and Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, Example 4.3 and
Figure 2, p. 26). In the Braess-inspired network of Example 4.3, with
`Ψ(x) = x_{sv}²/2 + x_{wt}²/2 + (5/2)(x_{vt} + x_{sw})`, every nonnegative flow satisfies
`Ψ(x) ≤ G(x) ≤ 2 Ψ(x)`; consequently, for all prices `0 ≤ λ₁ < λ₂` and equilibria
`x₁ ∈ WE(λ₁)`, `x₂ ∈ WE(λ₂)`, `G(x₂) ≤ 2 G(x₁)`. -/
theorem example_4_3_externality_at_most_doubles :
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
    (∀ x : N.Flow, (∀ ip, 0 ≤ x ip) → Ψ x ≤ Inst.totalExt g () x ∧ Inst.totalExt g () x ≤ 2 * Ψ x) ∧
      ∀ t₁ t₂ : ℝ, 0 ≤ t₁ → t₁ < t₂ →
        ∀ x₁ ∈ N.WE τ g (fun _ => t₁), ∀ x₂ ∈ N.WE τ g (fun _ => t₂),
          Inst.totalExt g () x₂ ≤ 2 * Inst.totalExt g () x₁ := by sorry

end CarbonPricingTraffic
