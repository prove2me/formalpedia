-- Prove2me | Theorems.hex_bb.hex_6b.Thm_CarbonPricingTraffic_section_6_1_bpr_emission_budgets
-- name    : CarbonPricingTraffic.section_6_1_bpr_emission_budgets
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T12:01:04.924948+00:00
-- url     : https://prove2.me/theorems/bb6be3d9-4453-528e-86cb-4aa1c640a390
-- title:
--   BPR-shaped congestion-dependent emissions: budgets scaled by $\approx 2.151$ are implementable
-- statement:
--   Emissions per vehicle typically grow with congestion, as in stop-and-go traffic. Model this by letting the emission per vehicle on edge $e$ be a BPR-shaped function of the edge load,
--   $$g_e(z)=A_e\bigl(1+B_e(z/C_e)^4\bigr),\qquad A_e,B_e\ge0,\ C_e>0,$$
--   the same shape as the travel times (15) of the computational study. The emission of a vehicle on path $p$ of commodity $i$ is $g_{i,p}(x)=\sum_{e\in p}g_e(x_e)$, and the total emission is $G(x)=\sum_{i,p}g_{i,p}(x)\,x_{i,p}$. Let
--   $$\beta=\tfrac45\cdot5^{-1/4}\approx0.535,\qquad\frac1{1-\beta}\approx2.151,$$
--   and let the travel times $\tau$ be continuous on $F$. Then for every strictly feasible emission budget $B$ (some feasible flow emits strictly less than $B$):
--
--   1. the relaxed budget $B/(1-\beta)$ is **implementable**: some carbon price $\lambda\ge0$ has a Wardrop equilibrium emitting at most $B/(1-\beta)$;
--   2. if $\tau$ moreover has a convex potential, $B/(1-\beta)$ is **strictly implementable**: some price $\lambda\ge0$ makes every Wardrop equilibrium emit at most $B/(1-\beta)$.
--
--   This instantiates Theorem 3.4 (and its strict version) for congestion-dependent emissions of BPR shape, whose smoothness parameters are $(1,\beta)$.
-- source:
--   Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, Theorem 3.4, p. 14 (smooth externalities, scaled budgets implementable) and its strict version; BPR functions, Section 6.1, p. 35, equation (15)

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model
import Definitions.hex_36.hex_c6.Def_CarbonPricingTraffic_Potentials

namespace CarbonPricingTraffic

/-- **Congestion-dependent (BPR-shaped) emissions: budgets scaled by `≈ 2.151` are implementable**
(Griesbach, Harks, Klimm, Markl and Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2,
Theorem 3.4, p. 14, and its strict version, applied to externality functions of the BPR shape (15),
Section 6.1, p. 35). Let `E` be a finite set of edges, `uses (i,p) e` say that path `p` of commodity
`i` uses edge `e`, `x_e` the edge loads, and let the emission per vehicle on edge `e` grow with
congestion like a BPR function, `g_e(z) = A_e (1 + B_e (z/C_e)^4)` with `A_e, B_e ≥ 0`, `C_e > 0`;
path emissions are `g_{i,p}(x) = ∑_{e ∈ p} g_e(x_e)`. Let `β = 4/5 · 5^{−1/4}` and let `τ` be
continuous on `F`. Then for every strictly feasible emission budget `B`:
1. the budget `B / (1 − β)` (`≈ 2.151 · B`) is implementable;
2. if `τ` moreover has a convex potential, `B / (1 − β)` is strictly implementable. -/
theorem section_6_1_bpr_emission_budgets (N : Inst) {E : Type} [Fintype E]
    (uses : N.Path → E → Prop) [∀ ip e, Decidable (uses ip e)] (A B C : E → ℝ)
    (hA : ∀ e, 0 ≤ A e) (hB : ∀ e, 0 ≤ B e) (hC : ∀ e, 0 < C e) (τ : N.Flow → N.Flow)
    (hτ : ContinuousOn τ N.feasible) (Bud : ℝ) :
    let load : N.Flow → E → ℝ := fun x e => ∑ ip ∈ Finset.univ.filter (fun ip => uses ip e), x ip
    let g : N.Flow → N.Flow := fun x ip =>
      ∑ e ∈ Finset.univ.filter (uses ip), A e * (1 + B e * (load x e / C e) ^ 4)
    N.StrictlyFeasible (fun (_ : Unit) => g) (fun _ => Bud) →
      N.BudgetImplementable τ (fun (_ : Unit) => g)
          (fun _ => 1 / (1 - 4 / 5 * (5 : ℝ) ^ (-(1 / 4 : ℝ))) * Bud) ∧
        ∀ Φ : N.Flow → ℝ, IsConvexPotential N.feasible Φ τ →
          N.StrictlyImplementable τ (fun (_ : Unit) => g)
            (fun _ => 1 / (1 - 4 / 5 * (5 : ℝ) ^ (-(1 / 4 : ℝ))) * Bud) := by sorry

end CarbonPricingTraffic
