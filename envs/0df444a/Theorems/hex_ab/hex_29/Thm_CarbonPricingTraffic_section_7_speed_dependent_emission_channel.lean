-- Prove2me | Theorems.hex_ab.hex_29.Thm_CarbonPricingTraffic_section_7_speed_dependent_emission_channel
-- name    : CarbonPricingTraffic.section_7_speed_dependent_emission_channel
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T19:08:08.936815+00:00
-- url     : https://prove2.me/theorems/ab29f7c8-1886-5fac-ad01-427889d02b70
-- title:
--   Time-affine emissions: carbon prices raise emissions only through travel time
-- statement:
--   Section 7 of the paper suggests replacing the distance proxy for emissions by speed-dependent emission functions. This theorem pins down the only channel through which a carbon price can then increase total emission.
--
--   Consider a non-atomic routing game with path travel times $\tau_p(x)$ that are monotone on feasible flows:
--
--   $$
--   \sum_p(\tau_p(x)-\tau_p(y))(x_p-y_p)\ge0 .
--   $$
--
--   Each path has a length $\ell_p$, and emissions are time-affine:
--
--   $$
--   g_p(x)=a\,\ell_p+c\,\tau_p(x),\qquad a>0,\ c\ge0 .
--   $$
--
--   Write $\mathrm{WE}(\lambda)$ for the Wardrop equilibria of the priced costs $\tau_p+\lambda g_p$. Write $G(x)=\sum_p g_p(x)x_p$ for the total emission, $L(x)=\sum_p\ell_p x_p$ for the driven distance and $T(x)=\sum_p\tau_p(x)x_p$ for the total travel time.
--
--   1. The total emission decomposes as
--
--   $$
--   G(x)=a\,L(x)+c\,T(x).
--   $$
--
--   2. For prices $0\le\lambda_1<\lambda_2$ and equilibria $x_1\in\mathrm{WE}(\lambda_1)$, $x_2\in\mathrm{WE}(\lambda_2)$,
--
--   $$
--   G(x_2)-G(x_1)\le c\,\bigl(T(x_2)-T(x_1)\bigr).
--   $$
--
--   3. In particular, if $G(x_2)>G(x_1)$, then $c>0$ and $T(x_2)>T(x_1)$.
--
--   So a higher carbon price never increases the distance-based part of the emissions. Any emission increase comes from extra congestion, and only when emissions depend on travel time ($c>0$). A two-route example on the platform (`section_7_speed_dependent_emission_increase`) shows that this channel really can produce an increase.
--
--
--   **Citation note.** The page reference in the Lean docstring is off; the correct reference is Lemma 4.1 (p. 25, of arXiv:2508.09280v2.
-- source:
--   Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, Section 7 (Conclusion), p. 40: speed-dependent emission functions; Lemma 4.1 (p. 25, monotonicity of the externality in the price)

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model

namespace CarbonPricingTraffic

/-- **Under time-affine emissions a carbon price can raise emissions only through travel time**
(Griesbach, Harks, Klimm, Markl and Warode, Carbon Pricing in Traffic Networks,
arXiv:2508.09280v2, Section 7, p. 40, speed-dependent emission functions; Lemma 4.1, p. 16).
Let the travel times be monotone and the emissions `g_p(x) = a ℓ_p + c τ_p(x)` with `a > 0`,
`c ≥ 0`. Then
1. the total emission splits as `G(x) = a L(x) + c T(x)`, with driven distance
   `L(x) = ∑ ℓ_p x_p` and total travel time `T(x) = ∑ τ_p(x) x_p`;
2. for prices `0 ≤ λ₁ < λ₂` and equilibria `x_k ∈ WE(λ_k)`,
   `G(x₂) − G(x₁) ≤ c (T(x₂) − T(x₁))`;
3. consequently, if `G(x₂) > G(x₁)` then `c > 0` and `T(x₂) > T(x₁)`. -/
theorem section_7_speed_dependent_emission_channel (N : Inst) (τ : N.Flow → N.Flow)
    (hmon : ∀ x ∈ N.feasible, ∀ y ∈ N.feasible, 0 ≤ ∑ ip, (τ x ip - τ y ip) * (x ip - y ip))
    (ℓ : N.Path → ℝ) (a c : ℝ) (ha : 0 < a) (hc : 0 ≤ c) :
    let g : Unit → N.Flow → N.Flow := fun _ x ip => a * ℓ ip + c * τ x ip
    (∀ x : N.Flow, N.totalExt g () x = a * N.G1 ℓ x + c * ∑ ip, τ x ip * x ip) ∧
    (∀ (l₁ l₂ : ℝ) (x₁ x₂ : N.Flow), 0 ≤ l₁ → l₁ < l₂ → x₁ ∈ N.WE τ g (fun _ => l₁) →
      x₂ ∈ N.WE τ g (fun _ => l₂) →
      N.totalExt g () x₂ - N.totalExt g () x₁ ≤
        c * (∑ ip, τ x₂ ip * x₂ ip - ∑ ip, τ x₁ ip * x₁ ip)) ∧
    (∀ (l₁ l₂ : ℝ) (x₁ x₂ : N.Flow), 0 ≤ l₁ → l₁ < l₂ → x₁ ∈ N.WE τ g (fun _ => l₁) →
      x₂ ∈ N.WE τ g (fun _ => l₂) → N.totalExt g () x₁ < N.totalExt g () x₂ →
      0 < c ∧ ∑ ip, τ x₁ ip * x₁ ip < ∑ ip, τ x₂ ip * x₂ ip) := by sorry

end CarbonPricingTraffic
