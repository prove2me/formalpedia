-- Prove2me | Theorems.hex_4c.hex_24.Thm_OfflineStochMatch_Attenuation_side_lc_two_budget
-- name    : OfflineStochMatch.Attenuation.side_lc_two_budget
-- status  : Open
-- author  : @Shuze Chen
-- created : 2026-12-01T16:26:35.640907+00:00
-- url     : https://prove2.me/theorems/4c24c3d4-4a28-581c-8650-8f3d77592e45
-- title:
--   Patience-two local inequality, budget form
-- statement:
--   This is the integrated-by-parts ("budget") form of the cubic patience-two inequality `side_lc_two_cubic`. It is equivalent to that inequality: the main fail term is integrated by parts, and what remains separates into a budget term, the kill edges, and an endpoint term.
--
--   Let $D$ be a finite set of edges, and for every $f\in D$ let $p_f\in[0,1]$ and $0\le a_f\le e^{-p_f/2}$. Put $r_f=1-p_f$, $q_f=1-p_fa_f/2$, and
--
--   $$\kappa_f=\frac{a_f}{q_f},\qquad \dot\kappa_f=\frac{a_f(1-a_f)}{q_f^2}.$$
--
--   Let $K=\sum_f\kappa_f$, $R=\sum_fr_f\kappa_f$, $c=\min\{1,1/R\}$ and $\Theta=cR$, and assume $\sum_fp_f\kappa_f+(1-c)R\le1$. Write $m_k=\sum_{g\in D}a_g^k$, and for $v\in[0,1]$ define
--
--   $$L(v)=vK-\sum_{k=1}^{6}\frac{m_k}{k}v^k,\qquad \Pi(v)=\sum_{f\in D}p_f\sum_{k=1}^{6}a_f^kv^{k-1},\qquad P_3(x)=1+x+\frac{x^2}{2}+\frac{x^3}{6}.$$
--
--   Then
--
--   $$
--   \begin{aligned}
--   0\le{}&(K-\Theta)\int_0^1e^{-vK}\,dv-\int_0^1e^{-vK}\,\Pi(v)\,P_3\big(L(v)\big)\,dv-\sum_{f\in D}p_fa_f\int_0^1e^{-vm_1-v^2m_2/2}\,\frac{(va_f)^6}{1-va_f}\,dv\\
--   &-e^{-K}\Big(L(1)+\frac{L(1)^2}{2}+\frac{L(1)^3}{6}+\frac{L(1)^4}{24}\Big)-\frac{K}{24}\int_0^1e^{-vK}L(v)^4\,dv\\
--   &+\sum_{f\in D}\Big[(\kappa_f-a_f)\int_0^1e^{-vK}(1+v\Theta)\,dv-(\kappa_f-\dot\kappa_f)\Big(\int_0^1v\,e^{-vK}(1+v\Theta)\,dv-c\,r_f\int_0^1v\,e^{-vK}\,dv\Big)\Big].
--   \end{aligned}
--   $$
--
--   **Role.** With $H(v)=\sum_fr_f\sum_{k\le6}a_f^kv^{k-1}$ one has $H=K-L'-\Pi$, and $\frac{d}{dv}\big[e^{-vK}P_4(L)\big]=-e^{-vK}(K-L')P_3(L)-\frac{K}{24}e^{-vK}L^4$, where $P_4(x)=P_3(x)+x^4/24$. Together with $K\int_0^1e^{-vK}dv=1-e^{-K}$, this turns the right-hand side of `side_lc_two_cubic` into the expression above. Note that $K-\Theta=\sum_fp_f\kappa_f+(1-c)R$ is exactly the budget quantity. In this form the fail edges enter only through the endpoint value $L(1)=\sum_g\big(\kappa_g-\sum_{k\le6}a_g^k/k\big)$ and the small quartic term, while the kill edges enter through $\Pi$. Numerically, the right-hand side divided by $\sum_fa_f^2$ is at least about $0.010$ on adversarial configurations.
--
--   **Formalization Note** $R$, $c$, $K$, $\Theta$ and the functions $L$, $H$, $\Pi$ (`Pk`) are passed as variables together with their defining equations; $H$ does not appear in the conclusion. Sums over $k$ are written over $k<6$ with exponent $k+1$.
-- source:
--   Own derivation; part of the Dynkin (sub-solution) argument completing the bound (9) on the one-sided relaxed probability in Brubach, Grammel, Ma, MacRury, Srinivasan, Improved Guarantees for Offline Stochastic Matching via New Ordered Contention Resolution Schemes, arXiv:2106.06892v3, Section 3.2, pp. 11-15

import Mathlib

namespace OfflineStochMatch.Attenuation

theorem side_lc_two_budget {ι : Type} [DecidableEq ι] (D : Finset ι) (a p : ι → ℝ)
    (hp : ∀ f ∈ D, 0 ≤ p f ∧ p f ≤ 1)
    (ha : ∀ f ∈ D, 0 ≤ a f ∧ a f ≤ Real.exp (-(p f / 2)))
    (R c K Θ : ℝ)
    (hR : R = ∑ f ∈ D, (1 - p f) * (a f / (1 - p f * a f / 2)))
    (hc : c = if R ≤ 1 then 1 else 1 / R)
    (hK : K = ∑ f ∈ D, a f / (1 - p f * a f / 2))
    (hΘ : Θ = c * R)
    (hbud : ∑ f ∈ D, p f * (a f / (1 - p f * a f / 2)) + (1 - c) * R ≤ 1)
    (L H : ℝ → ℝ)
    (hL : ∀ v, L v = v * K - ∑ k ∈ Finset.range 6, v ^ (k + 1) * (∑ g ∈ D, a g ^ (k + 1)) / (k + 1))
    (hH : ∀ v, H v = ∑ f ∈ D, (1 - p f) * ∑ k ∈ Finset.range 6, a f ^ (k + 1) * v ^ k)
    (Pk : ℝ → ℝ)
    (hPk : ∀ v, Pk v = ∑ f ∈ D, p f * ∑ k ∈ Finset.range 6, a f ^ (k + 1) * v ^ k) :
    0 ≤ (K - Θ) * (∫ v in (0 : ℝ)..1, Real.exp (-(v * K)))
      - (∫ v in (0 : ℝ)..1, Real.exp (-(v * K)) * Pk v * (1 + L v + L v ^ 2 / 2 + L v ^ 3 / 6))
      - (∑ f ∈ D, p f * a f * ∫ v in (0 : ℝ)..1,
          Real.exp (-(v * ∑ g ∈ D, a g) - v ^ 2 * (∑ g ∈ D, a g ^ 2) / 2) * (v * a f) ^ 6
            / (1 - v * a f))
      - Real.exp (-K) * (L 1 + L 1 ^ 2 / 2 + L 1 ^ 3 / 6 + L 1 ^ 4 / 24)
      - K / 24 * (∫ v in (0 : ℝ)..1, Real.exp (-(v * K)) * L v ^ 4)
      + ∑ f ∈ D, ((a f / (1 - p f * a f / 2) - a f) *
            (∫ v in (0 : ℝ)..1, Real.exp (-(v * K)) * (1 + v * Θ))
          - (a f / (1 - p f * a f / 2) - a f * (1 - a f) / (1 - p f * a f / 2) ^ 2) *
            ((∫ v in (0 : ℝ)..1, v * Real.exp (-(v * K)) * (1 + v * Θ))
              - c * (1 - p f) * (∫ v in (0 : ℝ)..1, v * Real.exp (-(v * K))))) := by sorry

end OfflineStochMatch.Attenuation
