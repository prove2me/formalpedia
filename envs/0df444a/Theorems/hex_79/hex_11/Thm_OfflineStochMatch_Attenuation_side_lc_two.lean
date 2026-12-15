-- Prove2me | Theorems.hex_79.hex_11.Thm_OfflineStochMatch_Attenuation_side_lc_two
-- name    : OfflineStochMatch.Attenuation.side_lc_two
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T09:21:06.826219+00:00
-- url     : https://prove2.me/theorems/79113bca-78d8-576c-b8b3-0798b93581cd
-- title:
--   Local sub-solution condition at patience two (first-fail form)
-- statement:
--   This is the patience-two case of the local sub-solution inequality `side_lc_cstar`, written in a form where every product of Bernoulli factors appears with a negative sign.
--
--   Let $D$ be a finite set of edges, and for every $f\in D$ let $p_f\in[0,1]$ and $0\le a_f\le e^{-p_f/2}$. Put $r_f=1-p_f$, $q_f=1-p_fa_f/2$ and
--
--   $$\kappa_f=\frac{a_f}{q_f},\qquad \dot\kappa_f=\frac{a_f(1-a_f)}{q_f^2}.$$
--
--   Let $K=\sum_{f\in D}\kappa_f$ and $R=\sum_{f\in D}r_f\kappa_f$. Let $c=\min\{1,1/R\}$ (that is, $c=1$ if $R\le1$ and $c=1/R$ otherwise) and $\Theta=cR$. Assume the budget condition $\sum_{f\in D}p_f\kappa_f+(1-c)R\le1$. Then
--
--   $$
--   \begin{aligned}
--   0\le{}&1-\prod_{g\in D}(1-a_g)-\sum_{f\in D}p_fa_f\int_0^1\prod_{g\in D\setminus\{f\}}(1-va_g)\,dv-\Theta\int_0^1e^{-vK}\,dv\\
--   &+\sum_{f\in D}\Big[(\kappa_f-a_f)\int_0^1e^{-vK}(1+v\Theta)\,dv-(\kappa_f-\dot\kappa_f)\Big(\int_0^1v\,e^{-vK}(1+v\Theta)\,dv-c\,r_f\int_0^1v\,e^{-vK}\,dv\Big)\Big].
--   \end{aligned}
--   $$
--
--   **Interpretation.** Let each edge $g$ independently carry an event at a uniform time in $[0,1]$ with probability $a_g$; the event is a *kill* with probability $p_g$ and a *fail* otherwise. The first line, without its last term, is the probability that the first event is a fail. The term $\Theta\int_0^1e^{-vK}dv$ is the same probability for a Poisson process with total rate $K$ and fail rate $\Theta$. The bracketed sum consists of explicit second-order corrections.
--
--   **Role.** For $n=2$, this expression equals the right-hand side of `side_lc_cstar`, by the Poisson integration-by-parts identity and the identity $\sum_f a_f\prod_{g\ne f}(1-va_g)=-\frac{d}{dv}\prod_g(1-va_g)$. Patience two is the tightest case: the inequality is sharp to second order in the limit of many small edges.
--
--   **Formalization Note** $R$, $c$, $K$ and $\Theta$ are passed as variables together with their defining equations.
-- source:
--   Own derivation; part of the Dynkin (sub-solution) argument completing the bound (9) on the one-sided relaxed probability in Brubach, Grammel, Ma, MacRury, Srinivasan, Improved Guarantees for Offline Stochastic Matching via New Ordered Contention Resolution Schemes, arXiv:2106.06892v3, Section 3.2, pp. 11-15

import Mathlib

namespace OfflineStochMatch.Attenuation

theorem side_lc_two {ι : Type} [DecidableEq ι] (D : Finset ι) (a p : ι → ℝ)
    (hp : ∀ f ∈ D, 0 ≤ p f ∧ p f ≤ 1)
    (ha : ∀ f ∈ D, 0 ≤ a f ∧ a f ≤ Real.exp (-(p f / 2)))
    (R c K Θ : ℝ)
    (hR : R = ∑ f ∈ D, (1 - p f) * (a f / (1 - p f * a f / 2)))
    (hc : c = if R ≤ 1 then 1 else 1 / R)
    (hK : K = ∑ f ∈ D, a f / (1 - p f * a f / 2))
    (hΘ : Θ = c * R)
    (hbud : ∑ f ∈ D, p f * (a f / (1 - p f * a f / 2)) + (1 - c) * R ≤ 1) :
    0 ≤ 1 - ∏ g ∈ D, (1 - a g)
      - (∑ f ∈ D, p f * a f * ∫ v in (0 : ℝ)..1, ∏ g ∈ D.erase f, (1 - v * a g))
      - Θ * (∫ v in (0 : ℝ)..1, Real.exp (-(v * K)))
      + ∑ f ∈ D, ((a f / (1 - p f * a f / 2) - a f) *
            (∫ v in (0 : ℝ)..1, Real.exp (-(v * K)) * (1 + v * Θ))
          - (a f / (1 - p f * a f / 2) - a f * (1 - a f) / (1 - p f * a f / 2) ^ 2) *
            ((∫ v in (0 : ℝ)..1, v * Real.exp (-(v * K)) * (1 + v * Θ))
              - c * (1 - p f) * (∫ v in (0 : ℝ)..1, v * Real.exp (-(v * K))))) := by sorry

end OfflineStochMatch.Attenuation
