-- Prove2me | Theorems.hex_91.hex_0f.Thm_SmoothAmbEq_Gaussian_lemma_D_1_jensen_steps
-- name    : SmoothAmbEq.Gaussian.lemma_D_1_jensen_steps
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T15:02:43.7084+00:00
-- url     : https://prove2.me/theorems/910f019f-dd82-55fd-abac-1d532e11ca8c
-- title:
--   Jensen steps in the proof of Lemma D.1: three-term convexity and the time-Hölder bound
-- statement:
--   Let $p\ge1$.
--
--   1. For all real numbers $a,b,c$,
--   $$\Big|\frac{a+b+c}{3}\Big|^p\le\frac13\Big(|a|^p+|b|^p+|c|^p\Big).$$
--   2. For $t\le s$ and every function $f$ such that $f$ and $|f|^p$ are integrable on $[t,s]$,
--   $$\Big|\int_t^sf(u)\,du\Big|^p\le(s-t)^{p-1}\int_t^s|f(u)|^p\,du.$$
--
--   These are the two applications of Jensen's inequality in the proof of Lemma D.1. The first splits the moment $|X^{z,\pi}_s|^p$ of the wealth written as $e^{r(s-t)}X_t+\int_t^se^{r(s-u)}\pi_u(z-r)\,du+\int_t^se^{r(s-u)}\pi_u\sigma\,dW_u$ into three terms. The second bounds the drift term by $(s-t)^{p-1}\int_t^s|\pi_u(z-r)|^p\,du$ and, with $p/2$ in place of $p$, the quadratic-variation term after the Burkholder–Davis–Gundy inequality.
-- source:
--   Guan, Liang, Xia, Equilibrium Portfolio Selection for Smooth Ambiguity Preferences, arXiv:2302.08181v1, Appendix D (Proof of Proposition 5.2), proof of Lemma D.1: the display |X/3|^p ≤ (1/3)(...) ≤ (1/3)(e^{pr(s-t)}|X_t|^p + (s-t)^{p-1}∫|·|^p + ...) and the subsequent Jensen step (s-t)^{p/2-1}∫|π|^p

import Mathlib

open MeasureTheory Set

namespace SmoothAmbEq.Gaussian

/-- The two Jensen steps in the proof of Lemma D.1 (Appendix D): for `p ≥ 1`,
(1) `|(a + b + c)/3|^p ≤ (|a|^p + |b|^p + |c|^p)/3`, and
(2) for `t ≤ s` and `f` with `f`, `|f|^p` integrable on `[t, s]`,
`|∫_t^s f|^p ≤ (s - t)^{p-1} ∫_t^s |f|^p`. -/
theorem lemma_D_1_jensen_steps (p : ℝ) (hp : 1 ≤ p) :
    (∀ a b c : ℝ, |(a + b + c) / 3| ^ p ≤ (|a| ^ p + |b| ^ p + |c| ^ p) / 3) ∧
    ∀ {t s : ℝ}, t ≤ s → ∀ f : ℝ → ℝ, IntervalIntegrable f volume t s →
      IntervalIntegrable (fun u => |f u| ^ p) volume t s →
      |∫ u in t..s, f u| ^ p ≤ (s - t) ^ (p - 1) * ∫ u in t..s, |f u| ^ p := by
  sorry

end SmoothAmbEq.Gaussian
