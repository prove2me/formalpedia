-- Prove2me | Theorems.hex_7b.hex_c5.Thm_PriorAgnosticAgg_RegGen_lehmer_half_arith_sandwich
-- name    : PriorAgnosticAgg.RegGen_lehmer_half_arith_sandwich
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T10:01:26.230901+00:00
-- url     : https://prove2.me/theorems/7bc56a89-4119-5221-b89c-480889c25459
-- title:
--   Aggregators between $L_{-1/2}$ and the arithmetic mean are general-minimax
-- statement:
--   **Every aggregator between the Lehmer mean $L_{-1/2}$ and the arithmetic mean is general-minimax.** Let $R_{\mathrm{Gen}}(f)$ be the worst-case expected squared regret of an aggregation function $f$ over all binary-state information structures with unknown state values (Section 4.2). Its minimax value is $\tfrac14$ (Corollary 4.2). If $f$ is Borel measurable and
--   $$\frac{x_1x_2}{x_1+x_2-\sqrt{x_1x_2}}\;\le\;f(x_1,x_2)\;\le\;\frac{x_1+x_2}{2}\qquad\text{for all }x_1,x_2\in[0,1],$$
--   then
--   $$R_{\mathrm{Gen}}(f)=\tfrac14 .$$
--   For $x_1,x_2>0$ the lower envelope equals the Lehmer mean
--   $$L_{-1/2}(x_1,x_2)=\frac{x_1^{-1/2}+x_2^{-1/2}}{x_1^{-3/2}+x_2^{-3/2}} .$$
--   It is $0$ when a report is $0$.
--
--   The band contains every Lehmer mean $L_p$ with $-\tfrac12\le p\le1$, as well as the harmonic, geometric and arithmetic means. The exponent $-\tfrac12$ is the second-order threshold for Lehmer means: near $(\tfrac12,\tfrac12)$, $L_p(\tfrac12+\varepsilon,\tfrac12-\varepsilon)=\tfrac12+2(p-1)\varepsilon^2+O(\varepsilon^4)$, and anti-coordination parity structures beat $\tfrac14$ once $p<-\tfrac12$.
--
--   **Formalization Note** With Lean's convention $0/0=0$, the lower envelope is $0$ at the origin.
-- source:
--   arXiv:2604.24517v2, Section 4.2 and Corollary 4.2 (p. 18-19): general information structures, minimax value 1/4

import Mathlib
import Definitions.hex_41.hex_36.Def_PriorAgnosticAgg_InfoClasses
universe u

namespace PriorAgnosticAgg
theorem RegGen_lehmer_half_arith_sandwich (f : ℝ → ℝ → ℝ) (hfm : Measurable (Function.uncurry f))
    (hsand : ∀ x₁ ∈ Set.Icc (0:ℝ) 1, ∀ x₂ ∈ Set.Icc (0:ℝ) 1,
      x₁ * x₂ / (x₁ + x₂ - Real.sqrt (x₁ * x₂)) ≤ f x₁ x₂ ∧ f x₁ x₂ ≤ (x₁ + x₂) / 2) :
    RegGen.{u} f = ((1 / 4 : ℝ) : EReal) := by sorry
end PriorAgnosticAgg
