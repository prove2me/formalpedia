-- Prove2me | Theorems.hex_90.hex_6b.Thm_CarbonPricingTraffic_corollary_4_3_polynomial_explicit_price
-- name    : CarbonPricingTraffic.corollary_4_3_polynomial_explicit_price
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T05:18:04.16269+00:00
-- url     : https://prove2.me/theorems/906bdc68-7ffe-57f4-acfb-7b50f697c0f1
-- title:
--   Polynomial edge externalities: the explicit price $(D+1)/(B-G(y))$ strictly implements $B/(1-\beta(d))$
-- statement:
--   Let the travel times $\tau$ have a convex potential $\Phi$, and consider a single externality class that is separable and polynomial in the edge loads $\ell_e(x)=\sum_{(i,p)}\delta_{e,(i,p)}x_{i,p}$ ($\delta\ge 0$):
--   $$
--   g_{i,p}(x)=\sum_{\kappa\in K}\sum_e\delta_{e,(i,p)}\,a_{\kappa,e}\,\ell_e(x)^{\kappa},
--   $$
--   where $K\subseteq[0,d]$ is a finite set of degrees, $d\ge0$, and $a_{\kappa,e}\ge0$. Write $G(x)=\sum_{(i,p)}g_{i,p}(x)\,x_{i,p}$ and $\beta(0)=0$, $\beta(d)=d/(d+1)^{(d+1)/d}$.
--
--   Let $y$ be a feasible flow with $G(y)<B$, and define
--   $$
--   D=\max_{x\in F}\,\langle\tau(y),\,y-x\rangle,\qquad \lambda=\frac{D+1}{B-G(y)}.
--   $$
--   Then:
--   1. $\lambda\ge 0$;
--   2. $\mathrm{WE}(\lambda)\neq\emptyset$;
--   3. every $x\in\mathrm{WE}(\lambda)$ satisfies $G(x)\le \dfrac{B}{1-\beta(d)}$;
--   4. in particular, the budget $B/(1-\beta(d))$ is strictly implementable.
--
--   For polynomial externalities, this answers the question raised before Theorem 4.2 in the single-class case. The fixed-point factor $1/(1-\beta(d))$ of Corollary 4.3(1), which is smaller than the convex-optimization factor $d+1$ of Corollary 4.3(2), is attained by an explicit price. That price is determined by a single linear program, and every equilibrium at that price respects the relaxed budget.
--
--   **Formalization Note.** $D$ is written as the supremum of $x\mapsto\langle\tau(y),y-x\rangle$ over $F$; it is a maximum because $F$ is compact.
-- source:
--   Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, Theorem 4.2 and its proof (p. 24) with rho = 1, single externality class, applied to the polynomial externalities of Corollary 4.3 (p. 23)

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model
import Definitions.hex_36.hex_c6.Def_CarbonPricingTraffic_Potentials
import Definitions.hex_c5.hex_db.Def_CarbonPricingTraffic_Smoothness

namespace CarbonPricingTraffic

/-- **Polynomial edge externalities: an explicit price strictly implements `B/(1 − β(d))`**
(Griesbach, Harks, Klimm, Markl and Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2,
Theorem 4.2, p. 24, with `ρ = 1`, applied to the polynomial externalities of Corollary 4.3, p. 23, for
a single externality class). Let `τ` have a convex potential `Φ`, and let the externality be separable
and polynomial in the edge loads `ℓ_e(x) = ∑_{(i,p)} δ_{e,(i,p)} x_{i,p}` (`δ ≥ 0`), with degrees
`K ⊆ [0, d]`, `d ≥ 0`, and coefficients `a_{κ,e} ≥ 0`. Let `y` be a feasible flow with `G(y) < B`, let
`D = max_{x ∈ F} ⟨τ(y), y − x⟩` (written `sSup` of the image of `F`), and set
`λ = (D + 1)/(B − G(y))`. Then `λ ≥ 0`, `WE(λ)` is nonempty, every `x ∈ WE(λ)` satisfies
`G(x) ≤ B/(1 − β(d))`, and in particular `B/(1 − β(d))` is strictly implementable. -/
theorem corollary_4_3_polynomial_explicit_price (N : Inst) (τ : N.Flow → N.Flow)
    (Φ : N.Flow → ℝ) (hΦ : IsConvexPotential N.feasible Φ τ) {E : Type} [Fintype E]
    (δ : E → N.Path → ℝ) (hδ : ∀ e k, 0 ≤ δ e k) (K : Finset ℝ) (d : ℝ) (hd : 0 ≤ d)
    (hK : ∀ κ ∈ K, 0 ≤ κ ∧ κ ≤ d) (a : ℝ → E → ℝ) (ha : ∀ κ e, 0 ≤ a κ e)
    (B : ℝ) (y : N.Flow) (hy : y ∈ N.feasible)
    (hyB : Inst.totalExt (fun (_ : Unit) => fun x k =>
      ∑ κ ∈ K, ∑ e, δ e k * (a κ e * (∑ l, δ e l * x l) ^ κ)) () y < B) :
    0 ≤ (sSup ((fun x => ∑ ip, τ y ip * (y ip - x ip)) '' N.feasible) + 1) /
        (B - Inst.totalExt (fun (_ : Unit) => fun x k =>
          ∑ κ ∈ K, ∑ e, δ e k * (a κ e * (∑ l, δ e l * x l) ^ κ)) () y) ∧
    (N.WE τ (fun (_ : Unit) => fun x k =>
        ∑ κ ∈ K, ∑ e, δ e k * (a κ e * (∑ l, δ e l * x l) ^ κ))
      (fun _ => (sSup ((fun x => ∑ ip, τ y ip * (y ip - x ip)) '' N.feasible) + 1) /
        (B - Inst.totalExt (fun (_ : Unit) => fun x k =>
          ∑ κ ∈ K, ∑ e, δ e k * (a κ e * (∑ l, δ e l * x l) ^ κ)) () y))).Nonempty ∧
    (∀ x ∈ N.WE τ (fun (_ : Unit) => fun x k =>
        ∑ κ ∈ K, ∑ e, δ e k * (a κ e * (∑ l, δ e l * x l) ^ κ))
      (fun _ => (sSup ((fun x => ∑ ip, τ y ip * (y ip - x ip)) '' N.feasible) + 1) /
        (B - Inst.totalExt (fun (_ : Unit) => fun x k =>
          ∑ κ ∈ K, ∑ e, δ e k * (a κ e * (∑ l, δ e l * x l) ^ κ)) () y)),
      Inst.totalExt (fun (_ : Unit) => fun x k =>
        ∑ κ ∈ K, ∑ e, δ e k * (a κ e * (∑ l, δ e l * x l) ^ κ)) () x ≤ B / (1 - betaFn d)) ∧
    N.StrictlyImplementable τ (fun (_ : Unit) => fun x k =>
      ∑ κ ∈ K, ∑ e, δ e k * (a κ e * (∑ l, δ e l * x l) ^ κ)) (fun _ => B / (1 - betaFn d)) := by sorry

end CarbonPricingTraffic
