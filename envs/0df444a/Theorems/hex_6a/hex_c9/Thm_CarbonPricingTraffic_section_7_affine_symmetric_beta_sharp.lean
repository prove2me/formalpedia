-- Prove2me | Theorems.hex_6a.hex_c9.Thm_CarbonPricingTraffic_section_7_affine_symmetric_beta_sharp
-- name    : CarbonPricingTraffic.section_7_affine_symmetric_beta_sharp
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T20:37:38.224077+00:00
-- url     : https://prove2.me/theorems/6ac90445-5f11-5b4b-b6c1-dc43c88eac2a
-- title:
--   Non-symmetric monotone affine travel times can have $\beta > 1/4$ (even $\beta > 1$)
-- statement:
--   For non-separable affine travel times $\tau(x)=Ax+b$ with $A$ **symmetric** positive semidefinite, the Correa et al. parameter satisfies [$\beta\le1/4$, which gives the carbon-inclusive price-of-anarchy bound $4/3$](p2m:theorem/8bac8b1f-35be-5fbb-9654-d9033b501a49) (Section 3.2 of the source, p. 14). This example shows that the symmetry assumption cannot be dropped, even when $A$ is strongly monotone.
--
--   **Example.** Consider one commodity with two paths $0$ and $1$, a parameter $s>0$, and travel times $\tau(x)=Ax$ with
--
--   $$
--   A=\begin{pmatrix}1&-s\\ s&1\end{pmatrix}.
--   $$
--
--   **Claim.**
--
--   1. For every $z$,
--   $$
--   \langle z,Az\rangle=z_0^2+z_1^2 ,
--   $$
--   so $A$ is strongly monotone; the skew-symmetric part contributes nothing. Only symmetry fails.
--   2. For the nonnegative flows $x=(1,0)$ and $y=(\tfrac12,\tfrac s2)$,
--   $$
--   \langle\tau(x),x\rangle=1,\qquad\langle\tau(x)-\tau(y),y\rangle=\tfrac14+\tfrac{s^2}4>\tfrac14\,\langle\tau(x),x\rangle .
--   $$
--
--   Hence $\beta\ge\frac14+\frac{s^2}4$ for this single function. This exceeds $1$ once $s\ge\sqrt3$, and at that point the smoothness framework of Section 3.2 gives no finite bound at all. For non-symmetric interactions between paths, monotonicity alone does not control $\beta$; the skew-symmetric part has to be accounted for separately.
-- source:
--   Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, Section 3.2 (p. 14, parameter beta(C) of Correa et al.); Section 7 (p. 40), beyond separable travel times

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model

namespace CarbonPricingTraffic

/-- **Symmetry cannot be dropped from `β ≤ 1/4` for non-separable affine travel times**
(Griesbach, Harks, Klimm, Markl and Warode, Carbon Pricing in Traffic Networks,
arXiv:2508.09280v2, Section 3.2, p. 14: the parameter `β(C)` of Correa et al.; Section 7, p. 40,
going beyond separable travel times). Consider one commodity with two paths `0, 1` and the
travel times `τ(x) = A x` with `A = [[1, −s], [s, 1]]`, `s > 0`. Then
1. `⟨z, A z⟩ = z₀² + z₁²` for every `z`, so `A` is strictly (even strongly) monotone — only its
   symmetry fails;
2. for the nonnegative flows `x = (1, 0)`, `y = (1/2, s/2)`,
   `⟨τ(x) − τ(y), y⟩ = 1/4 + s²/4 > (1/4) ⟨τ(x), x⟩ = 1/4`, so `β ≥ 1/4 + s²/4`, which exceeds `1`
   once `s ≥ √3`. -/
theorem section_7_affine_symmetric_beta_sharp (s : ℝ) (hs : 0 < s) :
    let N : Inst := { I := Unit, P := fun _ => Fin 2, d := fun _ => 1, d_pos := fun _ => one_pos }
    let A : N.Path → N.Path → ℝ := fun p q => if p.2 = q.2 then 1 else if p.2 = 0 then -s else s
    let τ : N.Flow → N.Flow := fun x p => ∑ q, A p q * x q
    (∀ z : N.Flow, ∑ p, z p * ∑ q, A p q * z q = ∑ p, z p ^ 2) ∧
    ∃ x y : N.Flow, (∀ p, 0 ≤ x p) ∧ (∀ p, 0 ≤ y p) ∧ ∑ p, τ x p * x p = 1 ∧
      ∑ p, (τ x p - τ y p) * y p = 1 / 4 + s ^ 2 / 4 ∧
      1 / 4 * ∑ p, τ x p * x p < ∑ p, (τ x p - τ y p) * y p := by sorry

end CarbonPricingTraffic
