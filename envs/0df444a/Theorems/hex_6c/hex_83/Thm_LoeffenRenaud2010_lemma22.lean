-- Prove2me | Theorems.hex_6c.hex_83.Thm_LoeffenRenaud2010_lemma22
-- name    : LoeffenRenaud2010.lemma22
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-30T07:06:14.800581+00:00
-- url     : https://prove2.me/theorems/6c83aedf-8878-5413-9554-040af38f2d2e
-- title:
--   Lemma 2.2: log-convex continuous renewal density
-- statement:
--   Let $f$ be a bounded nonnegative log-convex function on $(0,\infty)$, measurable when extended by zero, such that $\int_0^\infty e^{-\lambda x}f(x)\,dx<\infty$ for all sufficiently large $\lambda$. For $x\ge0$ define $R_0(x)=1$ and recursively $R_{n+1}(x)=\int_0^x R_n(x-y)f(y)\,dy$, extending all $R_n$ by zero below zero. Then the renewal series $\sum_{n=0}^\infty R_n(x)$ converges for every $x\ge0$. There exists a nonnegative log-convex function $z$, integrable on each $[0,x]$, such that $\sum_{n=0}^\infty R_n(x)=1+\int_0^x z(s)\,ds$ for every $x\ge0$.
-- source:
--   Loeffen and Renaud (2010), Insurance: Mathematics and Economics 46(1), 98–108, doi:10.1016/j.insmatheco.2009.09.006; accepted manuscript dated 21 September 2009, https://pure.manchester.ac.uk/ws/portalfiles/portal/24537020/POST-PEER-REVIEW-NON-PUBLISHERS.PDF, manuscript pp. 9–12.

import Definitions.hex_8a.hex_11.Def_LoeffenRenaud2010_Model
open MeasureTheory ProbabilityTheory Set Filter AvramDividend.Classical
open scoped NNReal ENNReal Topology BigOperators
noncomputable section
set_option autoImplicit false

theorem LoeffenRenaud2010.lemma22
    (f : ℝ → ℝ)
    (hmeas : Measurable (fun x : ℝ => if 0 < x then f x else 0))
    (hLC : LoeffenRenaud2010.LogConvex f)
    (hbound : ∃ M : ℝ, ∀ x > (0 : ℝ), f x ≤ M)
    (hLaplace : ∃ l₀ : ℝ, ∀ l > l₀,
      IntegrableOn (fun x => Real.exp (-l*x) * f x) (Ioi 0)) :
    ∃ z : ℝ → ℝ, LoeffenRenaud2010.LogConvex z ∧
      (∀ x ≥ (0 : ℝ),
        Summable (fun n : ℕ => LoeffenRenaud2010.renewalPower f n x) ∧
        IntervalIntegrable z volume 0 x ∧
        (∑' n : ℕ, LoeffenRenaud2010.renewalPower f n x) =
          1 + ∫ s in (0 : ℝ)..x, z s) := by sorry
