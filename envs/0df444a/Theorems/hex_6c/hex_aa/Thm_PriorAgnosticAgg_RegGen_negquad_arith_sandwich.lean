-- Prove2me | Theorems.hex_6c.hex_aa.Thm_PriorAgnosticAgg_RegGen_negquad_arith_sandwich
-- name    : PriorAgnosticAgg.RegGen_negquad_arith_sandwich
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T08:27:24.972557+00:00
-- url     : https://prove2.me/theorems/6caa5c64-b1b5-5a25-8b6c-a0be01a4b583
-- title:
--   Aggregators between $M_{-2}$ and the arithmetic mean are general-minimax
-- statement:
--   **Every aggregator between the power mean $M_{-2}$ and the arithmetic mean is general-minimax.** Let $R_{\mathrm{Gen}}(f)$ be the worst-case expected squared regret of an aggregation function $f$ over all binary-state information structures with unknown state values (Section 4.2). Its minimax value is $\tfrac14$ (Corollary 4.2). If $f$ is Borel measurable and
--   $$x_1x_2\sqrt{\frac{2}{x_1^2+x_2^2}}\;\le\;f(x_1,x_2)\;\le\;\frac{x_1+x_2}{2}\qquad\text{for all }x_1,x_2\in[0,1],$$
--   then
--   $$R_{\mathrm{Gen}}(f)=\tfrac14 .$$
--   The lower envelope is the power mean $M_{-2}(x_1,x_2)=\bigl(\tfrac12(x_1^{-2}+x_2^{-2})\bigr)^{-1/2}$, read as $0$ when a report is $0$.
--
--   The band contains every power mean $M_p$ with $-2\le p\le1$: the harmonic, geometric and arithmetic means, and every measurable selection or mixture of them. The lower envelope cannot be lowered much: $R_{\mathrm{Gen}}(M_p)>\tfrac14$ for $p\le-3$, and parity information structures beat $\tfrac14$ for every power mean with $p<-2$.
--
--   **Formalization Note** With Lean's convention $x/0=0$, the lower envelope is $0$ at the origin.
-- source:
--   arXiv:2604.24517v2, Section 4.2 and Corollary 4.2 (p. 18-19): general information structures, minimax value 1/4

import Mathlib
import Definitions.hex_41.hex_36.Def_PriorAgnosticAgg_InfoClasses
universe u

namespace PriorAgnosticAgg
theorem RegGen_negquad_arith_sandwich (f : ℝ → ℝ → ℝ) (hfm : Measurable (Function.uncurry f))
    (hsand : ∀ x₁ ∈ Set.Icc (0:ℝ) 1, ∀ x₂ ∈ Set.Icc (0:ℝ) 1,
      x₁ * x₂ * Real.sqrt (2 / (x₁ ^ 2 + x₂ ^ 2)) ≤ f x₁ x₂ ∧ f x₁ x₂ ≤ (x₁ + x₂) / 2) :
    RegGen.{u} f = ((1 / 4 : ℝ) : EReal) := by sorry
end PriorAgnosticAgg
