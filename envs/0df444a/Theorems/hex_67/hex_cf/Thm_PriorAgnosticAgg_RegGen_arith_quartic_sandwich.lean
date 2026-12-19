-- Prove2me | Theorems.hex_67.hex_cf.Thm_PriorAgnosticAgg_RegGen_arith_quartic_sandwich
-- name    : PriorAgnosticAgg.RegGen_arith_quartic_sandwich
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T08:16:12.017465+00:00
-- url     : https://prove2.me/theorems/67cf20ce-e343-5811-a5fa-097559adb08f
-- title:
--   Aggregators between the arithmetic and quartic means are general-minimax
-- statement:
--   **Every aggregator between the arithmetic and quartic means is general-minimax.** Let $R_{\mathrm{Gen}}(f)$ be the worst-case expected squared regret of an aggregation function $f$ over all binary-state information structures with unknown state values (Section 4.2). Its minimax value is $\tfrac14$ (Corollary 4.2). If $f$ is Borel measurable and
--   $$\frac{x_1+x_2}{2}\;\le\;f(x_1,x_2)\;\le\;\Bigl(\frac{x_1^4+x_2^4}{2}\Bigr)^{1/4}\qquad\text{for all }x_1,x_2\in[0,1],$$
--   then
--   $$R_{\mathrm{Gen}}(f)=\tfrac14 .$$
--
--   The band contains every power mean $M_p$ with $1\le p\le4$, and every measurable selection or mixture of them. The upper envelope cannot be raised much: $R_{\mathrm{Gen}}(M_p)>\tfrac14$ for $p\ge5$, and parity information structures beat $\tfrac14$ for every power mean with $p>4$.
-- source:
--   arXiv:2604.24517v2, Section 4.2 and Corollary 4.2 (p. 18-19): general information structures, minimax value 1/4

import Mathlib
import Definitions.hex_41.hex_36.Def_PriorAgnosticAgg_InfoClasses
universe u

namespace PriorAgnosticAgg
theorem RegGen_arith_quartic_sandwich (f : ℝ → ℝ → ℝ) (hfm : Measurable (Function.uncurry f))
    (hsand : ∀ x₁ ∈ Set.Icc (0:ℝ) 1, ∀ x₂ ∈ Set.Icc (0:ℝ) 1,
      (x₁ + x₂) / 2 ≤ f x₁ x₂ ∧ f x₁ x₂ ≤ ((x₁ ^ 4 + x₂ ^ 4) / 2) ^ (1 / 4 : ℝ)) :
    RegGen.{u} f = ((1 / 4 : ℝ) : EReal) := by sorry
end PriorAgnosticAgg
