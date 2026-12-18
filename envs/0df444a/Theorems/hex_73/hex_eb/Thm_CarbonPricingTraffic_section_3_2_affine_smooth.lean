-- Prove2me | Theorems.hex_73.hex_eb.Thm_CarbonPricingTraffic_section_3_2_affine_smooth
-- name    : CarbonPricingTraffic.section_3_2_affine_smooth
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T05:51:14.567488+00:00
-- url     : https://prove2.me/theorems/73ebd22a-f374-579f-a349-0da792f3e9e4
-- title:
--   Affine symmetric PSD externalities are $(1,\tfrac14)$-smooth; $\tfrac43 B$ is strictly implementable
-- statement:
--   Let $P$ be the set of commodity–path pairs, and consider an affine (possibly nonseparable) externality
--   $$
--   g(x)=A\,x+b,\qquad g_{(i,p)}(x)=\sum_{k\in P}A_{(i,p),k}\,x_k+b_{(i,p)},
--   $$
--   where $A\in\mathbb R^{P\times P}$ is symmetric and positive semidefinite ($v^\top Av\ge0$ for all $v$), $b\ge0$, and $g\ge0$ on the feasible set $F$. Then:
--
--   1. $g$ is $(1,\tfrac14)$-smooth: for all $x,y\in F$,
--   $$
--   \langle g(x),y\rangle\le\langle g(y),y\rangle+\tfrac14\langle g(x),x\rangle .
--   $$
--   2. If, moreover, the travel times $\tau$ are continuous on $F$ with a convex potential, then for every strictly feasible budget $B$ the budget $\tfrac43B$ is **strictly implementable**: some price $\lambda\ge0$ has $\mathrm{WE}(\lambda)\ne\emptyset$, and every $x\in\mathrm{WE}(\lambda)$ satisfies $G(x)\le\tfrac43B$.
--
--   The factor $\frac{\alpha}{1-\beta}=\frac43$ is the Roughgarden–Tardos price-of-anarchy bound for affine functions, recalled in Section 3.2. It also arises from Lemma 3.2 in the case of a constant symmetric Jacobian (nonlinearity $A=1$, asymmetry $\gamma=1$, so $\beta=\gamma^2A/4=\tfrac14$); here only semidefiniteness is needed. Item 2 combines this with Theorem 3.4, in its strict form for travel times with a convex potential.
-- source:
--   Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, Section 3.2 (pp. 14-15: Definition 3.1, PoA 4/3 for affine functions, Theorem 3.4); Lemma 3.2 (p. 16) with A = gamma = 1

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model
import Definitions.hex_36.hex_c6.Def_CarbonPricingTraffic_Potentials
import Definitions.hex_c5.hex_db.Def_CarbonPricingTraffic_Smoothness

namespace CarbonPricingTraffic

/-- **Affine symmetric externalities are `(1, 1/4)`-smooth; `4/3 · B` is strictly implementable**
(Griesbach, Harks, Klimm, Markl and Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2,
Section 3.2, pp. 14–15: Definition 3.1, the Roughgarden–Tardos bound `4/3` for affine functions, and
Theorem 3.4; the case of constant symmetric part (`A = γ = 1`) of Lemma 3.2, p. 16, with positive
semidefiniteness in place of definiteness). Let `g(x) = A x + b` with a symmetric positive
semidefinite matrix `A` and `b ≥ 0`, nonnegative on `F`. Then `g` is `(1, 1/4)`-smooth. If moreover
`τ` is continuous on `F` with a convex potential, then for every strictly feasible budget `B` the
budget `4/3 · B` is strictly implementable. -/
theorem section_3_2_affine_smooth (N : Inst) (A : N.Path → N.Path → ℝ) (hsym : ∀ i k, A i k = A k i)
    (hpsd : ∀ v : N.Flow, 0 ≤ ∑ i, ∑ k, v i * A i k * v k) (b : N.Flow) (hb : ∀ ip, 0 ≤ b ip)
    (hg : ∀ x ∈ N.feasible, ∀ ip, 0 ≤ ∑ k, A ip k * x k + b ip) :
    IsSmooth N (fun x ip => ∑ k, A ip k * x k + b ip) 1 (1 / 4) ∧
    ∀ (τ : N.Flow → N.Flow) (Φ : N.Flow → ℝ), IsConvexPotential N.feasible Φ τ →
      ContinuousOn τ N.feasible → ∀ B : ℝ,
        N.StrictlyFeasible (fun (_ : Unit) => fun x ip => ∑ k, A ip k * x k + b ip) (fun _ => B) →
        N.StrictlyImplementable τ (fun (_ : Unit) => fun x ip => ∑ k, A ip k * x k + b ip)
          (fun _ => 4 / 3 * B) := by sorry

end CarbonPricingTraffic
