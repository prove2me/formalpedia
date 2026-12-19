-- Prove2me | Theorems.hex_54.hex_38.Thm_CarbonPricingTraffic_section_1_2_heterogeneous_credit_scheme_system_optimum
-- name    : CarbonPricingTraffic.section_1_2_heterogeneous_credit_scheme_system_optimum
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T17:22:02.868494+00:00
-- url     : https://prove2.me/theorems/5438bd7b-b953-5c43-b5b9-3a075ddad4b5
-- title:
--   Credit schemes for heterogeneous users can implement the system-optimal loads
-- statement:
--   Yang and Wang asked whether a tradable credit scheme can be designed so that its market equilibrium is socially optimal, and Wang et al. and Zhu et al. studied the question for travellers with heterogeneous values of time (Section 1.2 of the paper). This theorem gives a positive answer for separable networks.
--
--   **Setting.** There is a finite edge set $E$. The load of edge $e$ is $\ell_e(x)=\sum_{(i,p):\,e\in p}x_{i,p}$, and the travel time of path $p$ is $\sum_{e\in p}t_e(\ell_e(x))$, where $z\mapsto z\,t_e(z)$ is strictly increasing on $[0,\infty)$. A credit scheme charges $\kappa_e\ge0$ credits for each use of edge $e$ and issues $B$ credits. At market price $\lambda$, a traveller of commodity $i$ (with $\alpha_i>0$ the reciprocal of the value of time) on path $p$ incurs
--   $$
--   \sum_{e\in p}t_e(\ell_e(x))+\alpha_i\,\lambda\sum_{e\in p}\kappa_e .
--   $$
--
--   **Theorem.** Let $x^*$ minimize the total travel time $\sum_e\ell_e(x)t_e(\ell_e(x))$ over all feasible flows. Then there are charges $\kappa\ge0$, a credit supply $B$, a price $\lambda>0$ and a feasible flow $u$ such that:
--
--   1. $\ell_e(u)=\ell_e(x^*)$ for every edge $e$;
--   2. $u$ is a Wardrop equilibrium for the costs above;
--   3. $\sum_{i,p}\bigl(\sum_{e\in p}\kappa_e\bigr)u_{i,p}\le B$, and $\lambda\bigl(\sum_{i,p}(\sum_{e\in p}\kappa_e)u_{i,p}-B\bigr)=0$.
--
--   So $(\lambda,u)$ is a market equilibrium of the scheme $(B,\kappa)$ that realizes the system-optimal edge loads, despite the heterogeneity. The proof takes [tolls enforcing the optimal loads](p2m:theorem/189bd6a0-61a7-588d-a525-3740a1d46a02) as credit charges and issues exactly as many credits as $u$ consumes.
-- source:
--   Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, Section 1, p. 4 ("Tradable credit schemes") and Section 1.2, p. 8 (Yang and Wang [62]: credit schemes attaining social optimum flows; Wang et al. [59], Zhu et al. [63]: heterogeneous values of time)

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model

namespace CarbonPricingTraffic

/-- **Tradable credit schemes with heterogeneous values of time can support the system-optimal
loads** (Griesbach, Harks, Klimm, Markl and Warode, Carbon Pricing in Traffic Networks,
arXiv:2508.09280v2, Section 1, p. 4, "Tradable credit schemes", and Section 1.2, p. 8: Yang and Wang
studied whether "the credit scheme can be chosen to attain desirable market-equilibrium flows, such
as social optimum flows"; Wang et al. and Zhu et al. extended the model to heterogeneous values of
time). Separable travel times `∑_{e ∈ p} t_e(ℓ_e(x))` with `z ↦ z t_e(z)` strictly increasing on
`[0, ∞)`; commodity `i` perceives a credit price `λ` as `α_i λ` time units per credit (`α_i > 0`).
If `x*` is a system optimum, there are nonnegative edge credit charges `κ_e`, a number of issued
credits `B` and a positive market price `λ` together with a feasible flow `u` with the same edge loads
as `x*` such that `(λ, u)` is a market equilibrium: `u` is a Wardrop equilibrium for
`∑_{e ∈ p} t_e(ℓ_e(x)) + α_i λ ∑_{e ∈ p} κ_e`, `u` uses at most `B` credits, and
`λ (credits used − B) = 0`. -/
theorem section_1_2_heterogeneous_credit_scheme_system_optimum (N : Inst) {E : Type} [Fintype E]
    (uses : N.Path → E → Prop) [∀ ip e, Decidable (uses ip e)] (α : N.I → ℝ)
    (hα : ∀ i, 0 < α i) (t : E → ℝ → ℝ)
    (ht : ∀ e, StrictMonoOn (fun z => z * t e z) (Set.Ici 0))
    (xs : N.Flow) (hxs : xs ∈ N.feasible)
    (hSO : ∀ x ∈ N.feasible,
      ∑ e, (∑ ip ∈ Finset.univ.filter (fun ip => uses ip e), xs ip) *
          t e (∑ ip ∈ Finset.univ.filter (fun ip => uses ip e), xs ip) ≤
        ∑ e, (∑ ip ∈ Finset.univ.filter (fun ip => uses ip e), x ip) *
          t e (∑ ip ∈ Finset.univ.filter (fun ip => uses ip e), x ip)) :
    ∃ (κ : E → ℝ) (B lam : ℝ) (u : N.Flow), (∀ e, 0 ≤ κ e) ∧ 0 < lam ∧ u ∈ N.feasible ∧
      (∀ e, ∑ ip ∈ Finset.univ.filter (fun ip => uses ip e), u ip =
        ∑ ip ∈ Finset.univ.filter (fun ip => uses ip e), xs ip) ∧
      N.IsWardrop (fun x ip =>
          ∑ e ∈ Finset.univ.filter (uses ip),
              t e (∑ jq ∈ Finset.univ.filter (fun jq => uses jq e), x jq) +
            α ip.1 * lam * ∑ e ∈ Finset.univ.filter (uses ip), κ e) u ∧
      ∑ ip, (∑ e ∈ Finset.univ.filter (uses ip), κ e) * u ip ≤ B ∧
      lam * (∑ ip, (∑ e ∈ Finset.univ.filter (uses ip), κ e) * u ip - B) = 0 := by sorry

end CarbonPricingTraffic
