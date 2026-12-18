-- Prove2me | Theorems.hex_c6.hex_a0.Thm_CarbonPricingTraffic_corollary_4_3_polynomial_factor
-- name    : CarbonPricingTraffic.corollary_4_3_polynomial_factor
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T05:54:18.020471+00:00
-- url     : https://prove2.me/theorems/c6a0ccc6-c44e-53d2-aab8-fac4f238272a
-- title:
--   Polynomial externalities: $\sigma(\mathcal C_d)\le R(\mathcal C_d)\le 1/(1-\beta(d))$
-- statement:
--   For $d\ge0$, let $\mathcal C_d$ be the class of separable externality functions that are polynomial in the edge loads with degrees in $[0,d]$. Over all instances, $\mathcal C_d$ consists of the functions
--   $$
--   c_k(x)=\sum_{\kappa\in K}\sum_{e\in E}\delta_{e,k}\,a_{\kappa,e}\,\ell_e(x)^{\kappa},\qquad \ell_e(x)=\sum_l\delta_{e,l}\,x_l,
--   $$
--   where $E$ is a finite set of edges, $\delta\ge0$ are edge–path incidence weights, $a\ge0$, and $K\subseteq[0,d]$ is finite. Let $\beta(0)=0$ and $\beta(d)=d/(d+1)^{(d+1)/d}$ for $d>0$. Then
--   $$
--   \sigma(\mathcal C_d)\;\le\;R(\mathcal C_d)\;\le\;\frac{1}{1-\beta(d)},
--   $$
--   where $R$ is the smoothness bound of Section 3.2 and $\sigma$ is the implementability factor (the least factor such that scaling every strictly feasible budget by it makes the budget implementable, for all continuous travel times and all externalities from the class).
--
--   In words, the implementability factor of polynomial externalities inherits the classical price-of-anarchy bound for degree-$d$ polynomials. This is an instance of the remark after Corollary 3.2 that $\sigma(\mathcal C)$ inherits most upper bounds on the PoA. For affine externalities ($d=1$) the factor is $4/3$.
-- source:
--   Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, Corollary 3.2 and the following remark (p. 16), with the smoothness step of the proof of Corollary 4.3 (p. 23)

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model
import Definitions.hex_36.hex_c6.Def_CarbonPricingTraffic_Potentials
import Definitions.hex_c5.hex_db.Def_CarbonPricingTraffic_Smoothness

namespace CarbonPricingTraffic

/-- **Implementability factor of polynomial edge externalities** (Griesbach, Harks, Klimm, Markl and
Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, Corollary 3.2, p. 16, and the
smoothness step of the proof of Corollary 4.3, p. 23). Let `C_d` be the class of separable externality
functions that are polynomial in the edge loads with degrees in `[0, d]`: `c_k(x) =
∑_{κ ∈ K} ∑_e δ_{e,k} a_{κ,e} ℓ_e(x)^κ` with `ℓ_e(x) = ∑_l δ_{e,l} x_l`, `δ ≥ 0`, `a ≥ 0`,
`K ⊆ [0, d]` finite. Then its smoothness bound and its implementability factor satisfy
`σ(C_d) ≤ R(C_d) ≤ 1/(1 − β(d))`. -/
theorem corollary_4_3_polynomial_factor (d : ℝ) (hd : 0 ≤ d) :
    implementabilityFactor (fun N c => ∃ (E : Type) (_ : Fintype E) (δ : E → N.Path → ℝ)
        (K : Finset ℝ) (a : ℝ → E → ℝ), (∀ e k, 0 ≤ δ e k) ∧ (∀ κ ∈ K, 0 ≤ κ ∧ κ ≤ d) ∧
        (∀ κ e, 0 ≤ a κ e) ∧
        c = fun x k => ∑ κ ∈ K, ∑ e, δ e k * (a κ e * (∑ l, δ e l * x l) ^ κ)) ≤
      smoothnessBound (fun N c => ∃ (E : Type) (_ : Fintype E) (δ : E → N.Path → ℝ)
        (K : Finset ℝ) (a : ℝ → E → ℝ), (∀ e k, 0 ≤ δ e k) ∧ (∀ κ ∈ K, 0 ≤ κ ∧ κ ≤ d) ∧
        (∀ κ e, 0 ≤ a κ e) ∧
        c = fun x k => ∑ κ ∈ K, ∑ e, δ e k * (a κ e * (∑ l, δ e l * x l) ^ κ)) ∧
    smoothnessBound (fun N c => ∃ (E : Type) (_ : Fintype E) (δ : E → N.Path → ℝ)
        (K : Finset ℝ) (a : ℝ → E → ℝ), (∀ e k, 0 ≤ δ e k) ∧ (∀ κ ∈ K, 0 ≤ κ ∧ κ ≤ d) ∧
        (∀ κ e, 0 ≤ a κ e) ∧
        c = fun x k => ∑ κ ∈ K, ∑ e, δ e k * (a κ e * (∑ l, δ e l * x l) ^ κ)) ≤
      ENNReal.ofReal (1 / (1 - betaFn d)) := by sorry

end CarbonPricingTraffic
