-- Prove2me | Theorems.hex_59.hex_95.Thm_MetricTSPSublinear_claim_8_2_8_4_rates
-- name    : MetricTSPSublinear.claim_8_2_8_4_rates
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T17:45:32.417215+00:00
-- url     : https://prove2.me/theorems/59951c80-75b0-47ed-81eb-e8fb5bf08fba
-- title:
--   Claims 8.2, 8.4: $nr^2/\ell=\widehat M n^{-3a/10}$ and $\widehat M r/\ell=\widehat M n^{-2a/5}$
-- statement:
--   The parameter arithmetic behind **Claims 8.2 and 8.4** of Azarmehr–Behnezhad. Claim 8.2 bounds the expected weight lost when cutting hanging subtrees at cell boundaries by $O(Mr/\ell)=o(M)$. Claim 8.4 bounds the expected loss from guarded vertices by $O(nr^2/\ell)=o(M)$, and the paper concludes: "By the choices $r=\widehat M n^{-1+a/10}$ and $\ell=\widehat M n^{-1+a/2}$, and since $\widehat M=\Theta(M)$, $O(nr^2/\ell)=O(\widehat M n^{-3a/10})=o(M)$."
--
--   **Setting.** Let $\widehat M>0$ and $a>0$. For $n>0$, put
--   $$r=\widehat M\,n^{-1+a/10},\qquad \ell=\widehat M\,n^{-1+a/2}.$$
--
--   **Claim.**
--
--   1. For every real $n>0$,
--   $$\frac{n\,r^2}{\ell}=\widehat M\,n^{-3a/10},\qquad \frac{\widehat M\,r}{\ell}=\widehat M\,n^{-2a/5}.$$
--   2. As $n\to\infty$ over the integers, $\widehat M n^{-3a/10}\to0$ and $\widehat M n^{-2a/5}\to0$.
--
--   Since $\widehat M=\Theta(M)$, the two losses are $o(M)$, as used in Claims 8.2 and 8.4 and hence in Lemma 8.3.
--
--   **Formalization Note** The $o(M)$ statements are expressed as limits of the ratio to $\widehat M$, i.e. the factors $n^{-3a/10}$ and $n^{-2a/5}$ tend to $0$; the theorem states the limit of $\widehat M$ times these factors for fixed $\widehat M$.
-- source:
--   Azarmehr, Behnezhad, Metric TSP in Sublinear Time: Breaking Two Approximation, arXiv:2611.04283, Section 8, Claim 8.2 (p.25) and proof of Claim 8.4 (p.26)

import Mathlib

namespace MetricTSPSublinear

theorem claim_8_2_8_4_rates (Mhat a : ℝ) (hM : 0 < Mhat) (ha : 0 < a) :
    (∀ n : ℝ, 0 < n →
      n * (Mhat * n ^ (-1 + a / 10)) ^ 2 / (Mhat * n ^ (-1 + a / 2)) = Mhat * n ^ (-(3 * a / 10)) ∧
      Mhat * (Mhat * n ^ (-1 + a / 10)) / (Mhat * n ^ (-1 + a / 2)) = Mhat * n ^ (-(2 * a / 5))) ∧
    Filter.Tendsto (fun n : ℕ => Mhat * (n : ℝ) ^ (-(3 * a / 10))) Filter.atTop (nhds 0) ∧
    Filter.Tendsto (fun n : ℕ => Mhat * (n : ℝ) ^ (-(2 * a / 5))) Filter.atTop (nhds 0) := by sorry

end MetricTSPSublinear
