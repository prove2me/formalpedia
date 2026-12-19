-- Prove2me | Theorems.hex_8f.hex_c0.Thm_CarbonPricingTraffic_section_1_2_dafermos_affine_potential
-- name    : CarbonPricingTraffic.section_1_2_dafermos_affine_potential
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T15:25:20.428142+00:00
-- url     : https://prove2.me/theorems/8fc06147-284b-59d9-9710-81381dc6221c
-- title:
--   Dafermos: symmetric PSD affine costs have a convex potential (Def. 4.1)
-- statement:
--   This is Dafermos' result for affine, nonseparable travel times, stated in the paper's own notion of a convex potential (Definition 4.1).
--
--   Let $\mathcal P$ be the set of commodity–path pairs, and consider path costs
--   $$c(x)=Ax+b,\qquad c_p(x)=\sum_qA_{pq}x_q+b_p,$$
--   with $A\in\mathbb R^{\mathcal P\times\mathcal P}$ **symmetric** ($A_{pq}=A_{qp}$) and **positive semidefinite** ($\sum_{p,q}v_pA_{pq}v_q\ge0$ for all $v$). Let
--   $$\Phi(x)=\tfrac12\sum_{p,q}x_pA_{pq}x_q+\sum_pb_px_p .$$
--   Then:
--
--   1. $\Phi$ is a convex potential of $c$ on the orthant $\mathbb R^{\mathcal P}_{\ge0}$: it is differentiable there, its gradient (computed within the orthant) is $\nabla\Phi(x)=c(x)$, and it is convex on the orthant;
--   2. in particular, $\Phi$ is a convex potential of $c$ on the set $F$ of feasible flows, exactly as required in Definition 4.1;
--   3. consequently (Proposition 4.1), a Wardrop equilibrium for $c$ exists.
--
--   Hence every result of Section 4 that assumes a convex potential applies to nonseparable affine travel times with a symmetric positive semidefinite Jacobian. Examples are Proposition 4.1, Theorem 4.1, Corollary 4.1, Theorem 4.2 and Lemma 4.1.
-- source:
--   Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, Section 1.2, p. 8 (Dafermos [17]); Definition 4.1 and Proposition 4.1, p. 18; S. Dafermos, Traffic equilibrium and variational inequalities, Transportation Science 14 (1980)

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model
import Definitions.hex_36.hex_c6.Def_CarbonPricingTraffic_Potentials

namespace CarbonPricingTraffic

/-- **Dafermos (affine case): the quadratic `½⟨x, Ax⟩ + ⟨b, x⟩` is a convex potential**
(Griesbach, Harks, Klimm, Markl and Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2,
Section 1.2, p. 8: "Dafermos [17] showed that Wardrop equilibria with nonseparable edge travel times
are the solution to a convex optimization problem when the Jacobian matrix of the travel time
function is symmetric and positive semidefinite"; Definition 4.1, p. 18, and Proposition 4.1, p. 18).
For path costs `c(x) = A x + b` with `A` symmetric and positive semidefinite, the function
`Φ(x) = ½ ∑_{p,q} x_p A_{pq} x_q + ∑_p b_p x_p` is a convex potential of `c` in the sense of
Definition 4.1, both on the orthant `ℝ^P_{≥0}` and on the feasible set `F`; consequently a Wardrop
equilibrium for `c` exists. -/
theorem section_1_2_dafermos_affine_potential (N : Inst) (A : N.Path → N.Path → ℝ) (b : N.Path → ℝ)
    (hsym : ∀ p q, A p q = A q p) (hpsd : ∀ v : N.Flow, 0 ≤ ∑ p, ∑ q, v p * A p q * v q) :
    let c : N.Flow → N.Flow := fun x p => ∑ q, A p q * x q + b p
    let Φ : N.Flow → ℝ := fun x => (1 / 2) * ∑ p, ∑ q, x p * A p q * x q + ∑ p, b p * x p
    IsConvexPotential (Set.Ici 0) Φ c ∧ IsConvexPotential N.feasible Φ c ∧
      ∃ x, N.IsWardrop c x := by sorry

end CarbonPricingTraffic
