-- Prove2me | Theorems.hex_cd.hex_dd.Thm_CarbonPricingTraffic_section_7_robust_price_implementation_error
-- name    : CarbonPricingTraffic.section_7_robust_price_implementation_error
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T23:11:49.320761+00:00
-- url     : https://prove2.me/theorems/cddd29bc-5e96-5bf0-9119-e379cbd15ec0
-- title:
--   Carbon prices robust to implementation error
-- statement:
--   This result concerns carbon prices that are robust to errors in the price actually charged.
--
--   Let $\tau$ be $\mu$-strongly monotone on the set $F$ of feasible flows ($\mu>0$), and let $g\in\mathbb R^P$ be constant per-unit emission factors with total emissions $G(z)=\sum_pg_pz_p$. Let $x\in\mathrm{WE}(\tau+\lambda g)$ be an equilibrium at the intended price $\lambda$, and let $y\in\mathrm{WE}(\tau+\lambda' g)$ be an equilibrium at the price $\lambda'$ actually charged. Then:
--
--   1. **Lipschitz bound.** $$\mu\,|G(y)-G(x)|\le|\lambda'-\lambda|\,\|g\|^2.$$
--   2. **Monotonicity.** If $\lambda\le\lambda'$, then $G(y)\le G(x)$.
--   3. **One-sided certificate.** Let $\rho\ge0$ and suppose $\lambda'\ge\lambda-\rho$. If
--   $$\rho\,\|g\|^2\le\mu\,\delta\qquad\text{and}\qquad G(x)\le B-\delta,$$
--   then $G(y)\le B$.
--
--   The certificate says that only undercharging needs a safety margin. A budget met with slack $\delta$ at the intended price stays met under any price error whose downward part is at most $\mu\delta/\|g\|^2$, while overcharging never breaks the budget.
-- source:
--   Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, https://arxiv.org/abs/2508.09280, Section 7 (Conclusion), p. 40 (robust pricing rules); Lemma 4.1, p. 25 (monotonicity of total externality in the price)

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model

namespace CarbonPricingTraffic

/-- **Carbon prices robust to implementation error** (Griesbach, Harks, Klimm, Markl and Warode,
Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, Section 7, p. 40: "It would be useful to
develop pricing rules that are robust to equilibrium selection and to uncertain travel-time and
emission parameters"; Lemma 4.1, p. 25, monotonicity of the total externality in the price).
Let `τ` be `μ`-strongly monotone on the feasible set (`μ > 0`), let `g` be constant emission factors,
and let `x ∈ WE(τ + λ g)` and `y ∈ WE(τ + λ' g)` be equilibria at an intended price `λ` and at the
price `λ'` actually charged. Then
1. (Lipschitz) `μ |G(y) − G(x)| ≤ |λ' − λ| ‖g‖²`;
2. (monotone) if `λ ≤ λ'` then `G(y) ≤ G(x)`;
3. (one-sided certificate) if `ρ ≥ 0`, `λ' ≥ λ − ρ`, `ρ ‖g‖² ≤ μ δ` and `G(x) ≤ B − δ`, then
   `G(y) ≤ B`: only undercharging needs a safety margin, and overcharging is always safe. -/
theorem section_7_robust_price_implementation_error (N : Inst) (τ : N.Flow → N.Flow) (μ : ℝ) (hμ : 0 < μ)
    (hsm : ∀ x ∈ N.feasible, ∀ y ∈ N.feasible,
      μ * ∑ ip, (x ip - y ip) ^ 2 ≤ ∑ ip, (τ x ip - τ y ip) * (x ip - y ip))
    (g : N.Path → ℝ) (l l' : ℝ) (x y : N.Flow)
    (hx : x ∈ N.WE1 τ g l) (hy : y ∈ N.WE1 τ g l') :
    μ * |N.G1 g y - N.G1 g x| ≤ |l' - l| * ∑ ip, g ip ^ 2 ∧
    (l ≤ l' → N.G1 g y ≤ N.G1 g x) ∧
    ∀ ρ δ B : ℝ, 0 ≤ ρ → l - ρ ≤ l' → ρ * ∑ ip, g ip ^ 2 ≤ μ * δ → N.G1 g x ≤ B - δ →
      N.G1 g y ≤ B := by sorry

end CarbonPricingTraffic
