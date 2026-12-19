-- Prove2me | Theorems.hex_56.hex_37.Thm_CarbonPricingTraffic_section_7_affine_nonsymmetric_poa_unbounded
-- name    : CarbonPricingTraffic.section_7_affine_nonsymmetric_poa_unbounded
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T20:40:02.965373+00:00
-- url     : https://prove2.me/theorems/56378445-e2e7-551a-812f-81d38d6f499a
-- title:
--   Non-symmetric strongly monotone affine travel times: unbounded price of anarchy
-- statement:
--   Section 3.2 of the source (p. 14) recalls the price-of-anarchy bound $4/3$ for affine travel times, obtained through the parameter $\beta(\mathcal C)$ of Correa et al. For non-separable affine travel times with a symmetric positive semidefinite matrix, the [same $4/3$ bound holds](p2m:theorem/8bac8b1f-35be-5fbb-9654-d9033b501a49). This example shows that **without symmetry** the price of anarchy is unbounded, even when the matrix is strongly monotone and travel times are nonnegative.
--
--   **Example.** One commodity with demand $1$ chooses between two paths $0$ and $1$. Let $s \ge 0$ and
--
--   $$
--   \tau(x)=Ax+b,\qquad A=\begin{pmatrix}1&-s\\ s&1\end{pmatrix},\qquad b=\begin{pmatrix}s\\0\end{pmatrix},
--   $$
--
--   so that $\tau_0(x)=x_0-sx_1+s$ and $\tau_1(x)=sx_0+x_1$.
--
--   **Claim.**
--
--   1. $\langle z,Az\rangle=z_0^2+z_1^2$ for every $z$: $A$ is strongly monotone but not symmetric.
--   2. Travel times are nonnegative on all feasible flows.
--   3. The flow $x=(\tfrac12,\tfrac12)$ is a Wardrop equilibrium without pricing, with total travel time
--   $$
--   \langle\tau(x),x\rangle=\frac{1+s}2 .
--   $$
--   4. The feasible flow $y=(0,1)$ has total travel time $\langle\tau(y),y\rangle=1$.
--
--   Hence the price of anarchy of this instance is at least $(1+s)/2$, which grows without bound in $s$. Equilibrium guarantees of the Roughgarden–Tardos type therefore need symmetry, or some other control of the skew part, once travel times are not separable. Monotonicity alone, which is enough for existence, uniqueness and the monotone response of emissions to prices (Lemma 4.1), is not enough for efficiency.
-- source:
--   Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, Section 3.2 (p. 14, price of anarchy 4/3 for affine functions via beta(C)); Section 7 (p. 40), beyond separable travel times

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model

namespace CarbonPricingTraffic

/-- **Non-symmetric monotone affine travel times: the price of anarchy is unbounded**
(Griesbach, Harks, Klimm, Markl and Warode, Carbon Pricing in Traffic Networks,
arXiv:2508.09280v2, Section 3.2, p. 14: price of anarchy `4/3` for affine functions via `β(C)`;
Section 7, p. 40, going beyond separable travel times). One commodity with demand `1` chooses
between two paths `0, 1` with travel times `τ(x) = A x + b`, where
`A = [[1, −s], [s, 1]]`, `b = (s, 0)` and `s ≥ 0`. Then
1. `⟨z, A z⟩ = z₀² + z₁²` for every `z` (`A` is strongly monotone, but not symmetric);
2. travel times are nonnegative on all feasible flows;
3. the flow `x = (1/2, 1/2)` is a Wardrop equilibrium (without pricing) with total travel time
   `⟨τ(x), x⟩ = (1 + s)/2`;
4. the feasible flow `y = (0, 1)` has total travel time `⟨τ(y), y⟩ = 1`.
Hence the price of anarchy is at least `(1 + s)/2`, which is unbounded in `s`, in contrast with the
`4/3` bound for symmetric positive semidefinite `A`. -/
theorem section_7_affine_nonsymmetric_poa_unbounded (s : ℝ) (hs : 0 ≤ s) :
    let N : Inst := { I := Unit, P := fun _ => Fin 2, d := fun _ => 1, d_pos := fun _ => one_pos }
    let A : N.Path → N.Path → ℝ := fun p q => if p.2 = q.2 then 1 else if p.2 = 0 then -s else s
    let b : N.Path → ℝ := fun p => if p.2 = 0 then s else 0
    let τ : N.Flow → N.Flow := fun x p => ∑ q, A p q * x q + b p
    let x : N.Flow := fun _ => 1 / 2
    let y : N.Flow := fun p => if p.2 = 0 then 0 else 1
    (∀ z : N.Flow, ∑ p, z p * ∑ q, A p q * z q = ∑ p, z p ^ 2) ∧
    (∀ z ∈ N.feasible, ∀ p, 0 ≤ τ z p) ∧
    x ∈ N.WE1 τ (fun _ => 0) 0 ∧ ∑ p, τ x p * x p = (1 + s) / 2 ∧
    y ∈ N.feasible ∧ ∑ p, τ y p * y p = 1 := by sorry

end CarbonPricingTraffic
