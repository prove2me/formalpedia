-- Prove2me | Theorems.hex_5a.hex_91.Thm_CarbonPricingTraffic_section_7_affine_emission_curve_piecewise_affine
-- name    : CarbonPricingTraffic.section_7_affine_emission_curve_piecewise_affine
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T22:36:14.65303+00:00
-- url     : https://prove2.me/theorems/5a914d3a-06f2-5d2e-9147-f62ea7477bd4
-- title:
--   Non-separable affine travel times: the emission curve is continuous, piecewise affine ($\le 2^{|P|}$ breakpoints), nonincreasing, eventually minimal
-- statement:
--   For strictly monotone affine travel times, including non-separable and non-symmetric ones, the emission curve, i.e. total externality of the equilibrium as a function of the carbon price, has an exact finite description. This is the function on which the binary search of Theorem 5.2 operates.
--
--   Let $P$ be the set of commodity–path pairs, and let the travel times be
--   $$\tau_p(x)=\sum_{q\in P}A_{p,q}\,x_q+b_p .$$
--   Here $A$ is strictly monotone: $\langle z,Az\rangle>0$ for every nonzero $z$. Let $g$ be constant externality factors, $G(x)=\sum_p g_p x_p$, and let $x(\lambda)$ be the unique Wardrop equilibrium at price $\lambda$. Write $\Gamma(\lambda)=G(x(\lambda))$. Then:
--
--   1. $\Gamma$ is continuous on $[0,\infty)$, and there are breakpoints $0=t_0<t_1<\dots<t_n$ with $n\le 2^{|P|}$ such that $\Gamma$ is affine on each $[t_{k-1},t_k]$ and on $[t_n,\infty)$;
--   2. $\Gamma$ is nonincreasing;
--   3. there is a price $T\ge0$ from which on $\Gamma$ equals the minimal emission of any feasible flow:
--   $$\Gamma(\lambda)\le G(y)\quad\text{for all }\lambda\ge T\text{ and all feasible } y .$$
--
--   The emission curve thus decreases in at most $2^{|P|}$ linear steps from the unpriced emission $G(x(0))$ to the minimum feasible emission. Each feasible budget is therefore met first on one of these linear pieces.
--
--   **Formalization Note.** The scalar curve $\lambda\mapsto\Gamma(\lambda)$ is recorded as a vector indexed by `Unit`, so that the platform predicate `IsContPiecewiseAffine` from `Def_CarbonPricingTraffic_PiecewiseAffine` applies to it.
-- source:
--   Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, https://arxiv.org/abs/2508.09280: proof of Theorem 5.2 (p. 32); Lemma 4.1 (p. 25); Corollary 3.1 (p. 13); Section 6.2 (p. 36); Section 7 (p. 40).

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model
import Definitions.hex_75.hex_07.Def_CarbonPricingTraffic_PiecewiseAffine

namespace CarbonPricingTraffic

/-- **Strictly monotone affine (non-separable) travel times: the emission curve `λ ↦ G(x(λ))` is
continuous, piecewise affine with at most `2^|P|` breakpoints, nonincreasing, and eventually equal to
the minimum feasible emission** (Griesbach, Harks, Klimm, Markl and Warode, Carbon Pricing in Traffic
Networks, arXiv:2508.09280v2: proof of Theorem 5.2, p. 32, "the total externality is also unique and
affine in the interval"; Lemma 4.1, p. 25; Corollary 3.1, p. 13; Section 6.2, p. 36, the total
emission as a function of the price; Section 7, p. 40, extending the algorithms beyond separable
piecewise-affine travel times). Let `τ_p(x) = ∑_q A_{p,q} x_q + b_p` with a strictly monotone matrix
`A` (`⟨z, A z⟩ > 0` for every nonzero `z`; `A` need not be symmetric), constant externality factors
`g`, `G(x) = ∑_p g_p x_p`, and `x(λ)` the unique Wardrop equilibrium at price `λ`. Then
1. `λ ↦ G(x(λ))` is continuous on `[0, ∞)` and affine between consecutive breakpoints
   `0 = t_0 < … < t_n` and on `[t_n, ∞)`, with `n ≤ 2^|P|` (recorded as a `Unit`-indexed vector);
2. `λ ↦ G(x(λ))` is nonincreasing on `ℝ`;
3. there is `T ≥ 0` with `G(x(λ)) ≤ G(y)` for every `λ ≥ T` and every feasible flow `y`. -/
theorem section_7_affine_emission_curve_piecewise_affine (N : Inst) (A : N.Path → N.Path → ℝ) (b : N.Path → ℝ) (g0 : N.Path → ℝ)
    (hA : ∀ z : N.Flow, z ≠ 0 → 0 < ∑ p, z p * ∑ q, A p q * z q) :
    let τ : N.Flow → N.Flow := fun x p => ∑ q, A p q * x q + b p
    ∃ xf : ℝ → N.Flow, (∀ (l : ℝ) (y : N.Flow), y ∈ N.WE1 τ g0 l ↔ y = xf l) ∧
      ∃ n : ℕ, n ≤ 2 ^ Fintype.card N.Path ∧
        IsContPiecewiseAffine (fun l (_ : Unit) => N.G1 g0 (xf l)) n ∧
        Antitone (fun l => N.G1 g0 (xf l)) ∧
        ∃ T : ℝ, 0 ≤ T ∧ ∀ l, T ≤ l → ∀ y ∈ N.feasible, N.G1 g0 (xf l) ≤ N.G1 g0 y := by sorry

end CarbonPricingTraffic
