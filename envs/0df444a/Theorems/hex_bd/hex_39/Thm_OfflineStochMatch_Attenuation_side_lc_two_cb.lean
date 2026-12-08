-- Prove2me | Theorems.hex_bd.hex_39.Thm_OfflineStochMatch_Attenuation_side_lc_two_cb
-- name    : OfflineStochMatch.Attenuation.side_lc_two_cb
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-08T13:51:40.723485+00:00
-- url     : https://prove2.me/theorems/bd391c1f-00e2-5d01-8503-d0a315a45d7e
-- title:
--   Patience-two local inequality for $R\ge 9/5$: product-free crude form
-- statement:
--   This is a product-free form of the patience-two local inequality `side_lc_two` in the regime of large fail mass $R\ge 9/5$.
--
--   Let $D$ be a finite set of edges, and for every $f\in D$ let $p_f\in[0,1]$ and $0\le a_f\le e^{-p_f/2}$. Put $r_f=1-p_f$, $q_f=1-p_fa_f/2$ and
--
--   $$\kappa_f=\frac{a_f}{q_f},\qquad \dot\kappa_f=\frac{a_f(1-a_f)}{q_f^2}.$$
--
--   Let $K=\sum_f\kappa_f$, $R=\sum_fr_f\kappa_f$, $c=\min\{1,1/R\}$, $\Theta=cR$ and $A=\sum_fa_f$. Assume the budget condition $\sum_fp_f\kappa_f+(1-c)R\le1$ and $R\ge 9/5$ (so $c=1/R$, $\Theta=1$ and $K\le2$). Then
--
--   $$
--   \begin{aligned}
--   0\le{}&1-e^{-A}-\sum_{f\in D}p_fa_f\int_0^1e^{-v(A-a_f)}\,dv-\Theta\int_0^1e^{-vK}\,dv\\
--   &+\sum_{f\in D}\Big[(\kappa_f-a_f)\int_0^1e^{-vK}(1+v\Theta)\,dv-(\kappa_f-\dot\kappa_f)\Big(\int_0^1v\,e^{-vK}(1+v\Theta)\,dv-c\,r_f\int_0^1v\,e^{-vK}\,dv\Big)\Big].
--   \end{aligned}
--   $$
--
--   **Role.** Since $1-x\le e^{-x}$, we have $\prod_g(1-a_g)\le e^{-A}$ and $\prod_{g\ne f}(1-va_g)\le e^{-v(A-a_f)}$. So this statement implies the case $R\ge9/5$ of `side_lc_two`. All products of Bernoulli factors are gone: given the totals $A$, $K$ and $R$, the right-hand side is a sum of explicit per-edge terms. Numerically, adversarial search gives a minimum of about $0.058$, attained at $R=9/5$ with the budget saturated. So this regime has a large absolute margin, unlike the tight regime $R\le1$.
--
--   **Formalization Note** $R$, $c$, $K$ and $\Theta$ are passed as variables together with their defining equations; $A-a_f$ is written as the sum over $D\setminus\{f\}$.
-- source:
--   Own derivation; part of the Dynkin (sub-solution) argument completing the bound (9) on the one-sided relaxed probability in Brubach, Grammel, Ma, MacRury, Srinivasan, Improved Guarantees for Offline Stochastic Matching via New Ordered Contention Resolution Schemes, arXiv:2106.06892v3, Section 3.2, pp. 11-15

import Mathlib

namespace OfflineStochMatch.Attenuation

theorem side_lc_two_cb {ι : Type} [DecidableEq ι] (D : Finset ι) (a p : ι → ℝ)
    (hp : ∀ f ∈ D, 0 ≤ p f ∧ p f ≤ 1)
    (ha : ∀ f ∈ D, 0 ≤ a f ∧ a f ≤ Real.exp (-(p f / 2)))
    (R c K Θ : ℝ)
    (hR : R = ∑ f ∈ D, (1 - p f) * (a f / (1 - p f * a f / 2)))
    (hc : c = if R ≤ 1 then 1 else 1 / R)
    (hK : K = ∑ f ∈ D, a f / (1 - p f * a f / 2))
    (hΘ : Θ = c * R)
    (hbud : ∑ f ∈ D, p f * (a f / (1 - p f * a f / 2)) + (1 - c) * R ≤ 1)
    (hRhigh : 9 / 5 ≤ R) :
    0 ≤ 1 - Real.exp (-∑ g ∈ D, a g)
      - (∑ f ∈ D, p f * a f * ∫ v in (0 : ℝ)..1, Real.exp (-(v * ∑ g ∈ D.erase f, a g)))
      - Θ * (∫ v in (0 : ℝ)..1, Real.exp (-(v * K)))
      + ∑ f ∈ D, ((a f / (1 - p f * a f / 2) - a f) *
            (∫ v in (0 : ℝ)..1, Real.exp (-(v * K)) * (1 + v * Θ))
          - (a f / (1 - p f * a f / 2) - a f * (1 - a f) / (1 - p f * a f / 2) ^ 2) *
            ((∫ v in (0 : ℝ)..1, v * Real.exp (-(v * K)) * (1 + v * Θ))
              - c * (1 - p f) * (∫ v in (0 : ℝ)..1, v * Real.exp (-(v * K))))) := by sorry

end OfflineStochMatch.Attenuation
