-- Prove2me | Theorems.hex_9f.hex_b9.Thm_CarbonPricingTraffic_section_1_cordon_pricing_per_entry
-- name    : CarbonPricingTraffic.section_1_cordon_pricing_per_entry
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T17:13:28.186486+00:00
-- url     : https://prove2.me/theorems/9fb969b0-b52f-5be4-8bd8-0ec58398beb0
-- title:
--   Cordon pricing per entry (Singapore) versus per trip (London)
-- statement:
--   Section 1 of the paper describes two variants of cordon pricing for a city center $C\subseteq V$, with entering edges $\delta^-(C)=\{(u,v)\in E: u\notin C,\ v\in C\}$:
--
--   - **per entry** (as in Singapore): a path pays the fee each time it enters the center, i.e. $n_{i,p}=|\delta^-(C)\cap p|$ times;
--   - **per trip** (as in London): a path pays once if it enters the center at all, i.e. $m_{i,p}=1$ if $\delta^-(C)\cap p\ne\emptyset$ and $m_{i,p}=0$ otherwise.
--
--   Both are constant single-class externalities. With a fee $\lambda\ge0$, a player of commodity $i$ on path $p$ pays $\tau_{i,p}(x)+\lambda n_{i,p}$ in the per-entry scheme.
--
--   **Theorem.** Assume that $\tau$ has a convex potential $\Phi$ (Definition 4.1).
--
--   1. *Monotonicity of entries.* Let $0\le\lambda_1<\lambda_2$, and let $x_1,x_2$ be Wardrop equilibria of the per-entry scheme at fees $\lambda_1,\lambda_2$. Then
--   $$
--   \sum_{i,p}n_{i,p}\,x_{2,i,p}\le\sum_{i,p}n_{i,p}\,x_{1,i,p}\qquad\text{and}\qquad\Phi(x_1)\le\Phi(x_2).
--   $$
--   2. *Comparison of the two schemes.* For every feasible flow $x$,
--   $$
--   \sum_{i,p}m_{i,p}\,x_{i,p}\le\sum_{i,p}n_{i,p}\,x_{i,p},
--   $$
--   with equality if and only if every path with $x_{i,p}>0$ enters the center at most once.
--
--   Part 1 is the per-entry counterpart of the [monotonicity of the London cordon flow](p2m:theorem/0692901e-9744-5b5b-b1c6-246c19361160); both follow from [Lemma 4.1](p2m:theorem/995d6415-3403-5064-af57-2b4df7f0f415). Part 2 quantifies the difference between the schemes: per-trip charges count trips into the center, per-entry charges count crossings, and the two coincide exactly when no used route leaves and re-enters the center.
-- source:
--   Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, Section 1, p. 4 ("Cordon pricing": g = |delta^-(C) ∩ p| per entry, or 1 if delta^-(C) ∩ p nonempty per trip), with Lemma 4.1, p. 25

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model
import Definitions.hex_36.hex_c6.Def_CarbonPricingTraffic_Potentials

namespace CarbonPricingTraffic

/-- **Cordon pricing per entry (Singapore scheme) versus per trip (London scheme)** (Griesbach,
Harks, Klimm, Markl and Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, Section 1,
p. 4, "Cordon pricing", with Lemma 4.1, p. 25). Let `enter ⊆ E` be the set `δ⁻(C)` of edges entering
the city center and `uses (i,p) e` say that path `p` of commodity `i` uses edge `e`. In the per-entry
scheme a path pays `n_{i,p} = |δ⁻(C) ∩ p|` fees; in the per-trip scheme it pays
`m_{i,p} = 1` if `δ⁻(C) ∩ p ≠ ∅` and `0` otherwise. If `τ` has a convex potential `Φ`, then
1. under the per-entry scheme the total number of entries `∑ n_{i,p} x_{i,p}` does not increase with
   the fee, and `Φ` does not decrease;
2. for every feasible `x`, `∑ m_{i,p} x_{i,p} ≤ ∑ n_{i,p} x_{i,p}`, with equality if and only if every
   path carrying positive flow enters the center at most once. -/
theorem section_1_cordon_pricing_per_entry (N : Inst) {E : Type} [Fintype E] (enter : Finset E)
    (uses : N.Path → E → Prop) [∀ ip e, Decidable (uses ip e)] (τ : N.Flow → N.Flow)
    (Φ : N.Flow → ℝ) (hΦ : IsConvexPotential N.feasible Φ τ) :
    (∀ (t₁ t₂ : ℝ) (x₁ x₂ : N.Flow), 0 ≤ t₁ → t₁ < t₂ →
      x₁ ∈ N.WE1 τ (fun ip => ((enter.filter (uses ip)).card : ℝ)) t₁ →
      x₂ ∈ N.WE1 τ (fun ip => ((enter.filter (uses ip)).card : ℝ)) t₂ →
      N.G1 (fun ip => ((enter.filter (uses ip)).card : ℝ)) x₂ ≤
        N.G1 (fun ip => ((enter.filter (uses ip)).card : ℝ)) x₁ ∧ Φ x₁ ≤ Φ x₂) ∧
    (∀ x ∈ N.feasible,
      N.G1 (fun ip => if (enter.filter (uses ip)).Nonempty then 1 else 0) x ≤
        N.G1 (fun ip => ((enter.filter (uses ip)).card : ℝ)) x ∧
      (N.G1 (fun ip => if (enter.filter (uses ip)).Nonempty then 1 else 0) x =
          N.G1 (fun ip => ((enter.filter (uses ip)).card : ℝ)) x ↔
        ∀ ip, 0 < x ip → (enter.filter (uses ip)).card ≤ 1)) := by sorry

end CarbonPricingTraffic
