-- Prove2me | Theorems.hex_b3.hex_a9.Thm_OfflineStochMatch_Attenuation_side_lc_two_U
-- name    : OfflineStochMatch.Attenuation.side_lc_two_U
-- status  : Open
-- author  : @Shuze Chen
-- created : 2026-12-01T14:33:18.58216+00:00
-- url     : https://prove2.me/theorems/b3a9b4dc-34da-551e-8c3e-d99de5ffb588
-- title:
--   Patience-two local inequality with decoupled kill terms
-- statement:
--   This is a decoupled form of the patience-two moment inequality `side_lc_two_moments`: in every kill term the moment exponential of $D\setminus\{f\}$ is replaced by the moment exponential of the whole edge set $D$ divided by $1-va_f$.
--
--   Let $D$ be a finite set of edges, and for every $f\in D$ let $p_f\in[0,1]$ and $0\le a_f\le e^{-p_f/2}$. Put $r_f=1-p_f$, $q_f=1-p_fa_f/2$, and
--
--   $$\kappa_f=\frac{a_f}{q_f},\qquad \dot\kappa_f=\frac{a_f(1-a_f)}{q_f^2}.$$
--
--   Let $K=\sum_f\kappa_f$, $R=\sum_fr_f\kappa_f$, $c=\min\{1,1/R\}$ and $\Theta=cR$, and assume $\sum_fp_f\kappa_f+(1-c)R\le1$. For $v\in[0,1]$ write
--
--   $$U(v)=\exp\Big(-\sum_{k=1}^{6}\frac{v^k}{k}\sum_{g\in D}a_g^k\Big).$$
--
--   Then
--
--   $$
--   \begin{aligned}
--   0\le{}&1-U(1)-\sum_{f\in D}p_fa_f\int_0^1\frac{U(v)}{1-va_f}\,dv-\Theta\int_0^1e^{-vK}\,dv\\
--   &+\sum_{f\in D}\Big[(\kappa_f-a_f)\int_0^1e^{-vK}(1+v\Theta)\,dv-(\kappa_f-\dot\kappa_f)\Big(\int_0^1v\,e^{-vK}(1+v\Theta)\,dv-c\,r_f\int_0^1v\,e^{-vK}\,dv\Big)\Big].
--   \end{aligned}
--   $$
--
--   **Role.** Since $\sum_{k=1}^{6}x^k/k\le-\log(1-x)$ for $0\le x<1$, the moment exponential of $D\setminus\{f\}$ is at most $U(v)/(1-va_f)$, so this inequality implies `side_lc_two_moments`. The right-hand side now depends on the configuration only through sums over edges of explicit one-edge functions, all weighted by the single function $U$. Numerically the right-hand side divided by $\sum_f a_f^2$ is at least about $0.0045$ (attained in the limit of many small edges); on finite configurations the smallest ratio found is about $0.017$.
--
--   **Formalization Note** $R$, $c$, $K$ and $\Theta$ are passed as variables together with their defining equations, and the exponent is written as $\sum_{k<6}(\sum_g (va_g)^{k+1})/(k+1)$. If $p_f=0$ and $a_f=1$ the integrand $U(v)/(1-va_f)$ is not integrable, but its coefficient $p_fa_f$ is then $0$.
-- source:
--   Own derivation; part of the Dynkin (sub-solution) argument completing the bound (9) on the one-sided relaxed probability in Brubach, Grammel, Ma, MacRury, Srinivasan, Improved Guarantees for Offline Stochastic Matching via New Ordered Contention Resolution Schemes, arXiv:2106.06892v3, Section 3.2, pp. 11-15

import Mathlib

namespace OfflineStochMatch.Attenuation

theorem side_lc_two_U {ι : Type} [DecidableEq ι] (D : Finset ι) (a p : ι → ℝ)
    (hp : ∀ f ∈ D, 0 ≤ p f ∧ p f ≤ 1)
    (ha : ∀ f ∈ D, 0 ≤ a f ∧ a f ≤ Real.exp (-(p f / 2)))
    (R c K Θ : ℝ)
    (hR : R = ∑ f ∈ D, (1 - p f) * (a f / (1 - p f * a f / 2)))
    (hc : c = if R ≤ 1 then 1 else 1 / R)
    (hK : K = ∑ f ∈ D, a f / (1 - p f * a f / 2))
    (hΘ : Θ = c * R)
    (hbud : ∑ f ∈ D, p f * (a f / (1 - p f * a f / 2)) + (1 - c) * R ≤ 1) :
    0 ≤ 1 - Real.exp (-∑ k ∈ Finset.range 6, (∑ g ∈ D, a g ^ (k + 1)) / (k + 1))
      - (∑ f ∈ D, p f * a f * ∫ v in (0 : ℝ)..1,
          Real.exp (-∑ k ∈ Finset.range 6, (∑ g ∈ D, (v * a g) ^ (k + 1)) / (k + 1))
            / (1 - v * a f))
      - Θ * (∫ v in (0 : ℝ)..1, Real.exp (-(v * K)))
      + ∑ f ∈ D, ((a f / (1 - p f * a f / 2) - a f) *
            (∫ v in (0 : ℝ)..1, Real.exp (-(v * K)) * (1 + v * Θ))
          - (a f / (1 - p f * a f / 2) - a f * (1 - a f) / (1 - p f * a f / 2) ^ 2) *
            ((∫ v in (0 : ℝ)..1, v * Real.exp (-(v * K)) * (1 + v * Θ))
              - c * (1 - p f) * (∫ v in (0 : ℝ)..1, v * Real.exp (-(v * K))))) := by sorry

end OfflineStochMatch.Attenuation
