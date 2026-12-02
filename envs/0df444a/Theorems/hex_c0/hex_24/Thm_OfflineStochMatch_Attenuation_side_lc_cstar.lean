-- Prove2me | Theorems.hex_c0.hex_24.Thm_OfflineStochMatch_Attenuation_side_lc_cstar
-- name    : OfflineStochMatch.Attenuation.side_lc_cstar
-- status  : Open
-- author  : @Shuze Chen
-- created : 2026-12-01T08:25:20.628039+00:00
-- url     : https://prove2.me/theorems/c024e9ab-444c-53f9-8275-1259b7a4e3bd
-- title:
--   Local sub-solution condition at the critical discount $c^*=\min\{1,(n-1)/R\}$
-- statement:
--   This is the critical-discount case of the local sub-solution inequality `side_lc`: the discount $c$ is fixed to the largest value allowed by the patience constraint.
--
--   Let $D$ be a finite set of edges, let $n\ge 2$ be an integer, and for every $f\in D$ let $p_f\in[0,1]$ and $0\le a_f\le e^{-p_f/2}$. Put $r_f=1-p_f$ and
--
--   $$\kappa_f=\frac{a_f}{1-p_fa_f/2},\qquad \dot\kappa_f=\frac{a_f(1-a_f)}{(1-p_fa_f/2)^2}.$$
--
--   Let $K=\sum_{f\in D}\kappa_f$ and $R=\sum_{f\in D}r_f\kappa_f$, and define the critical discount
--
--   $$c^*=\min\Big\{1,\ \frac{n-1}{R}\Big\},$$
--
--   that is, $c^*=1$ if $R\le n-1$ and $c^*=(n-1)/R$ otherwise. Put $\Theta=c^*R=\min\{R,n-1\}$ and assume the budget condition
--
--   $$\sum_{f\in D}p_f\kappa_f+(1-c^*)R\le 1 .$$
--
--   With $e_k(z)=\sum_{i<k}z^i/i!$ and, for $D'\subseteq D$,
--
--   $$V_k(D')=\int_0^1\ \sum_{F\subseteq D',\ |F|<k}\ \prod_{g\in F}v\,r_ga_g\prod_{g\in D'\setminus F}(1-v\,a_g)\,dv ,$$
--
--   we have
--
--   $$
--   \begin{aligned}
--   0\le{}&1-\Big(1+\sum_{f\in D}a_f\Big)\int_0^1 e^{-vK}e_n(v\Theta)\,dv+\Big(\sum_{f\in D}\dot\kappa_f\Big)\int_0^1 v\,e^{-vK}e_n(v\Theta)\,dv\\
--   &-c^*\Big(\sum_{f\in D}r_f\dot\kappa_f\Big)\int_0^1 v\,e^{-vK}e_{n-1}(v\Theta)\,dv+\sum_{f\in D}r_fa_f\,V_{n-1}(D\setminus\{f\}).
--   \end{aligned}
--   $$
--
--   **Role.** The right-hand side of `side_lc`, viewed as a function of the discount $c$ (with $\Theta=cR$), is nonincreasing in $c\ge 0$. Every admissible $c$ in `side_lc` satisfies $c\le c^*$, and the budget condition only gets easier as $c$ grows to $c^*$. Hence `side_lc` follows from this single critical case.
--
--   **Formalization Note** $R$, $c^*$, $K$ and $\Theta$ are passed as variables together with their defining equations; $c^*$ is written with an `if`. The sum defining $V_{n-1}$ is over the powerset of $D\setminus\{f\}$ filtered by cardinality.
-- source:
--   Own derivation; critical-discount case of side_lc, part of the Dynkin argument completing the bound (9) on the one-sided relaxed probability in Brubach, Grammel, Ma, MacRury, Srinivasan, Improved Guarantees for Offline Stochastic Matching via New Ordered Contention Resolution Schemes, arXiv:2106.06892v3, Section 3.2, pp. 11-15

import Mathlib

namespace OfflineStochMatch.Attenuation

theorem side_lc_cstar {ι : Type} [DecidableEq ι] (D : Finset ι) (a p : ι → ℝ) (n : ℕ)
    (hn : 2 ≤ n) (hp : ∀ f ∈ D, 0 ≤ p f ∧ p f ≤ 1)
    (ha : ∀ f ∈ D, 0 ≤ a f ∧ a f ≤ Real.exp (-(p f / 2)))
    (R c K Θ : ℝ)
    (hR : R = ∑ f ∈ D, (1 - p f) * (a f / (1 - p f * a f / 2)))
    (hc : c = if R ≤ (n : ℝ) - 1 then 1 else ((n : ℝ) - 1) / R)
    (hK : K = ∑ f ∈ D, a f / (1 - p f * a f / 2))
    (hΘ : Θ = c * R)
    (hbud : ∑ f ∈ D, p f * (a f / (1 - p f * a f / 2)) + (1 - c) * R ≤ 1) :
    0 ≤ 1 - (1 + ∑ f ∈ D, a f) *
          (∫ v in (0 : ℝ)..1, Real.exp (-(v * K)) *
            ∑ i ∈ Finset.range n, (v * Θ) ^ i / (i.factorial : ℝ))
      + (∑ f ∈ D, a f * (1 - a f) / (1 - p f * a f / 2) ^ 2) *
          (∫ v in (0 : ℝ)..1, v * Real.exp (-(v * K)) *
            ∑ i ∈ Finset.range n, (v * Θ) ^ i / (i.factorial : ℝ))
      - c * (∑ f ∈ D, (1 - p f) * (a f * (1 - a f) / (1 - p f * a f / 2) ^ 2)) *
          (∫ v in (0 : ℝ)..1, v * Real.exp (-(v * K)) *
            ∑ i ∈ Finset.range (n - 1), (v * Θ) ^ i / (i.factorial : ℝ))
      + ∑ f ∈ D, (1 - p f) * a f *
          ∫ v in (0 : ℝ)..1,
            ∑ F ∈ (D.erase f).powerset.filter (fun F => F.card < n - 1),
              (∏ g ∈ F, v * (1 - p g) * a g) * ∏ g ∈ D.erase f \ F, (1 - v * a g) := by sorry

end OfflineStochMatch.Attenuation
