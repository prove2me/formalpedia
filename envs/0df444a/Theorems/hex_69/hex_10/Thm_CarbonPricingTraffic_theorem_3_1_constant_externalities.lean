-- Prove2me | Theorems.hex_69.hex_10.Thm_CarbonPricingTraffic_theorem_3_1_constant_externalities
-- name    : CarbonPricingTraffic.theorem_3_1_constant_externalities
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T09:35:50.145362+00:00
-- url     : https://prove2.me/theorems/6910f6ff-2379-5026-8331-354811e38107
-- title:
--   Theorem 3.1 for constant externalities: implementable flows are budget-constrained equilibria
-- statement:
--   Let the travel times $\tau$ be arbitrary and let the externality functions be constant, $g_{i,p,j}(x)=g^0_{i,p,j}$, for a finite set $J$ of classes, so that $G_j(x)=\sum_{i,p}g^0_{i,p,j}x_{i,p}$. Then a flow $x$ is **implementable**, i.e. $x\in\mathrm{WE}(\lambda)$ for some price vector $\lambda\in\mathbb R^J_{\ge0}$, if and only if $x\in F$ and
--   $$\langle\tau(x),x\rangle\;\le\;\langle\tau(x),y\rangle\qquad\text{for every }y\in F\text{ with }G_j(y)\le G_j(x)\text{ for all }j\in J.$$
--
--   In words, $x$ is implementable exactly when no feasible flow causing no more of any externality is cheaper, measured at the travel times $\tau(x)$ that $x$ itself induces.
--
--   This is Theorem 3.1 (a flow $u$ is implementable iff it solves the linear program $\min\langle\tau(u),x\rangle$ over $x\in F$ with $\langle g_j(u),x-u\rangle\le0$) for constant externalities, where the linear constraints become $G_j(x)\le G_j(u)$. Equivalently, $x$ is implementable iff it is a market equilibrium of the credit scheme with budget $B=G(x)$.
-- source:
--   Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, Theorem 3.1, p. 10 (LP (1) characterization of implementable flows), specialized to constant externalities

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model

namespace CarbonPricingTraffic

/-- **Theorem 3.1 for constant externalities** (Griesbach, Harks, Klimm, Markl and Warode, Carbon
Pricing in Traffic Networks, arXiv:2508.09280v2, Theorem 3.1, p. 10: a flow `u` is implementable
iff it solves the linear program `min ⟨τ(u), x⟩` over `x ∈ F` with `⟨g_j(u), x − u⟩ ≤ 0`).
For arbitrary travel times `τ` and constant externalities `g_{i,p,j} = g0 j (i,p)`, a flow `x` is
implementable by prices `λ ∈ ℝ^J_{≥0}` if and only if `x` is feasible and no feasible flow `y`
with `G_j(y) ≤ G_j(x)` for all `j` is cheaper at the travel times `τ(x)`:
`⟨τ(x), x⟩ ≤ ⟨τ(x), y⟩`. -/
theorem theorem_3_1_constant_externalities (N : Inst) {J : Type} [Fintype J]
    (τ : N.Flow → N.Flow) (g0 : J → N.Path → ℝ) (x : N.Flow) :
    N.FlowImplementable τ (Inst.constExt g0) x ↔
      (x ∈ N.feasible ∧ ∀ y ∈ N.feasible,
        (∀ j, Inst.totalExt (Inst.constExt g0) j y ≤ Inst.totalExt (Inst.constExt g0) j x) →
          ∑ ip, τ x ip * x ip ≤ ∑ ip, τ x ip * y ip) := by sorry

end CarbonPricingTraffic
