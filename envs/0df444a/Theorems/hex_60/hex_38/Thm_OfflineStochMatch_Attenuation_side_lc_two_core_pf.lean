-- Prove2me | Theorems.hex_60.hex_38.Thm_OfflineStochMatch_Attenuation_side_lc_two_core_pf
-- name    : OfflineStochMatch.Attenuation.side_lc_two_core_pf
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-08T15:07:52.714343+00:00
-- url     : https://prove2.me/theorems/60382b75-8743-5a73-95f8-a3c26d42cf0a
-- title:
--   Patience-two core inequality, product-free form ($R\le 3/2$)
-- statement:
--   This is a product-free strengthening of the patience-two core inequality `side_lc_two_core`, the case $R\le 3/2$.
--
--   Let $D$ be a finite set of edges, and for every $f\in D$ let $p_f\in[0,1]$ and $0\le a_f\le e^{-p_f/2}$. Put $r_f=1-p_f$, $q_f=1-p_fa_f/2$,
--   $$\kappa_f=\frac{a_f}{q_f},\qquad \dot\kappa_f=\frac{a_f(1-a_f)}{q_f^2},$$
--   $K=\sum_f\kappa_f$, $R=\sum_f r_f\kappa_f$, $c=\min\{1,1/R\}$ and $\Theta=cR$. For $v\in[0,1]$ and an edge $g$ let
--   $$w_g(v)=\tfrac12(va_g)^2+\tfrac12(va_g)^3 .$$
--   Assume the budget condition $\sum_f p_f\kappa_f+(1-c)R\le 1$ and $R\le 3/2$. Then
--   $$
--   \begin{aligned}
--   0\le{}&\sum_{f\in D} r_fa_f\int_0^1 e^{-v\sum_{g\ne f}a_g}\Big(1-\sum_{g\ne f}w_g(v)\Big)\,dv-\Theta\int_0^1e^{-vK}\,dv\\
--   &+\sum_{f\in D}\Big[(\kappa_f-a_f)\int_0^1e^{-vK}(1+v\Theta)\,dv-(\kappa_f-\dot\kappa_f)\Big(\int_0^1v\,e^{-vK}(1+v\Theta)\,dv-c\,r_f\int_0^1v\,e^{-vK}\,dv\Big)\Big].
--   \end{aligned}
--   $$
--
--   **Role.** The first sum replaces the product $\prod_{g\ne f}(1-va_g)$ of `side_lc_two_core` by the lower bound $e^{-v\sum a_g}\big(1-\sum w_g\big)$. This bound follows from $1-x\ge e^{-x}\big(1-\tfrac{x^2}{2}-\tfrac{x^3}{2}\big)$ on $[0,1]$ and from the Weierstrass product inequality. It is exact to second order, which matters because the core inequality is tight at second order in the Poisson limit ($R=K=1$, many tiny edges). The statement involves only sums over the edges, so it is a function of a few per-edge power sums and closed-form exponential integrals.
--
--   **Numerical evidence.** The ratio of the right-hand side to $\sum_f a_f^2$ has minimum about $0.009$ near $R=K=1$, which matches the original inequality. Its absolute minimum over $1.2\le R\le 1.5$ is about $0.086$.
--
--   **Formalization Note.** $\sum_{g\ne f}$ is written as a sum over `D.erase f`. The sum of $w_g$ is inside the integrand, so it depends on $v$.
-- source:
--   Brubach, Grammel, Ma, Srinivasan, Improved Guarantees for Offline Stochastic Matching via new Ordered Contention Resolution Schemes, arXiv:2106.06892v3, Theorem 1 (attenuation analysis of the patience-two side probability); product-free relaxation of side_lc_two_core in this mission's decomposition

import Mathlib

namespace OfflineStochMatch.Attenuation

theorem side_lc_two_core_pf {ι : Type} [DecidableEq ι] (D : Finset ι) (a p : ι → ℝ)
    (hp : ∀ f ∈ D, 0 ≤ p f ∧ p f ≤ 1)
    (ha : ∀ f ∈ D, 0 ≤ a f ∧ a f ≤ Real.exp (-(p f / 2)))
    (R c K Θ : ℝ)
    (hR : R = ∑ f ∈ D, (1 - p f) * (a f / (1 - p f * a f / 2)))
    (hc : c = if R ≤ 1 then 1 else 1 / R)
    (hK : K = ∑ f ∈ D, a f / (1 - p f * a f / 2))
    (hΘ : Θ = c * R)
    (hbud : ∑ f ∈ D, p f * (a f / (1 - p f * a f / 2)) + (1 - c) * R ≤ 1)
    (hRlow : R ≤ 3 / 2) :
    0 ≤ (∑ f ∈ D, (1 - p f) * a f * ∫ v in (0 : ℝ)..1,
            Real.exp (-(v * ∑ g ∈ D.erase f, a g)) *
              (1 - ∑ g ∈ D.erase f, ((v * a g) ^ 2 / 2 + (v * a g) ^ 3 / 2)))
      - Θ * (∫ v in (0 : ℝ)..1, Real.exp (-(v * K)))
      + ∑ f ∈ D, ((a f / (1 - p f * a f / 2) - a f) *
            (∫ v in (0 : ℝ)..1, Real.exp (-(v * K)) * (1 + v * Θ))
          - (a f / (1 - p f * a f / 2) - a f * (1 - a f) / (1 - p f * a f / 2) ^ 2) *
            ((∫ v in (0 : ℝ)..1, v * Real.exp (-(v * K)) * (1 + v * Θ))
              - c * (1 - p f) * (∫ v in (0 : ℝ)..1, v * Real.exp (-(v * K))))) := by sorry

end OfflineStochMatch.Attenuation
