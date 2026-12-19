-- Prove2me | Theorems.hex_5c.hex_96.Thm_CarbonPricingTraffic_section_1_2_heterogeneous_restricted_tolls
-- name    : CarbonPricingTraffic.section_1_2_heterogeneous_restricted_tolls
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T17:45:56.009572+00:00
-- url     : https://prove2.me/theorems/5c96d01a-6ab6-5492-9d54-c3c69cfe3a5f
-- title:
--   Tolls with arc restrictions for heterogeneous users: LP characterization
-- statement:
--   This theorem characterizes the flows that tolls can enforce for heterogeneous players when only some edges can be tolled.
--
--   **Setting.** Let $E$ be a finite set of edges and let $T\subseteq E$ be the edges on which tolls may be levied. For a commodity–path pair $(i,p)$ write $e\in p$ if path $p$ of commodity $i$ uses edge $e$. Each commodity $i$ has a toll sensitivity $\alpha_i>0$. Under a toll vector $\theta\in\mathbb R^E$, a player of commodity $i$ on path $p$ incurs
--   $$c^\theta_{i,p}(x)=\tau_{i,p}(x)+\alpha_i\sum_{e\in p}\theta_e ,$$
--   where $\tau$ is an arbitrary travel-time function.
--
--   **Statement.** For a feasible flow $u$, the following are equivalent.
--
--   1. There is a toll vector $\theta$ with $\theta_e\ge0$ for all $e$ and $\theta_e=0$ for all $e\notin T$, such that $u$ is a Wardrop equilibrium for $c^\theta$.
--   2. $u$ is an optimal solution of the linear program
--   $$\min_{x\in F}\ \sum_{(i,p)}\frac{\tau_{i,p}(u)}{\alpha_i}\,x_{i,p}\qquad\text{s.t.}\qquad \sum_{(i,p):\,e\in p}x_{i,p}\le\sum_{(i,p):\,e\in p}u_{i,p}\quad\text{for all }e\in T .$$
--
--   In words, $u$ can be enforced by nonnegative tolls on the edges in $T$ exactly when no feasible flow is cheaper in toll-scaled travel time without increasing the (unweighted) traffic on any tollable edge.
--
--   Section 1.2 of the source cites Jelinek, Klaas and Schäfer for computing tolls with arc restrictions and heterogeneous players. This result combines two earlier ones: the characterization for heterogeneous players with all edges tollable (Cole et al., Fleischer et al., Karakostas–Kolliopoulos, Yang–Huang), and the characterization for homogeneous players with restricted support. For $T=E$ it reduces to the former. In both cases the result is an instance of the linear-programming characterization of implementable flows in Theorem 3.1 of the source.
-- source:
--   Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, Section 1.2 (Related work), p. 8: Jelinek, Klaas, Schaefer [30] (tolls with arc restrictions and heterogeneous players); derived from Theorem 3.1, p. 10

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model

namespace CarbonPricingTraffic

/-- **Tolls with arc restrictions for heterogeneous users** (Griesbach, Harks, Klimm, Markl and
Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, Section 1.2, p. 8: "Bonifaci et al.
[7] and Jelinek et al. [30] considered a generalization of the problem with an edge-dependent upper
bound on the toll", where Jelinek, Klaas and Schäfer compute tolls with arc restrictions for
heterogeneous players; derived from Theorem 3.1, p. 10). Let `E` be a finite set of edges, `T ⊆ E`
the edges on which tolls may be levied, `uses (i,p) e` say that path `p` of commodity `i` uses `e`,
and `α_i > 0` the toll sensitivity of commodity `i`, so a player of commodity `i` on path `p`
incurs `τ_{i,p}(x) + α_i ∑_{e ∈ p} θ_e`. A feasible flow `u` is a Wardrop equilibrium for some
nonnegative tolls supported on `T` if and only if `u` minimizes `∑ (τ_{i,p}(u) / α_i) x_{i,p}` over
all feasible `x` whose (unweighted) loads on the tollable edges `e ∈ T` do not exceed those of
`u`. -/
theorem section_1_2_heterogeneous_restricted_tolls (N : Inst) {E : Type} [Fintype E]
    [DecidableEq E] (T : Finset E) (uses : N.Path → E → Prop) [∀ ip e, Decidable (uses ip e)]
    (α : N.I → ℝ) (hα : ∀ i, 0 < α i) (τ : N.Flow → N.Flow) (u : N.Flow) (hu : u ∈ N.feasible) :
    (∃ θ : E → ℝ, (∀ e, 0 ≤ θ e) ∧ (∀ e, e ∉ T → θ e = 0) ∧
      N.IsWardrop (fun x ip => τ x ip + α ip.1 * ∑ e ∈ Finset.univ.filter (uses ip), θ e) u) ↔
    ∀ x ∈ N.feasible,
      (∀ e ∈ T, ∑ ip ∈ Finset.univ.filter (fun ip => uses ip e), x ip ≤
        ∑ ip ∈ Finset.univ.filter (fun ip => uses ip e), u ip) →
      ∑ ip, τ u ip / α ip.1 * u ip ≤ ∑ ip, τ u ip / α ip.1 * x ip := by sorry

end CarbonPricingTraffic
