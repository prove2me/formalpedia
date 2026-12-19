-- Prove2me | Theorems.hex_74.hex_79.Thm_PriorAgnosticAgg_RegGen_band_sandwich
-- name    : PriorAgnosticAgg.RegGen_band_sandwich
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T10:30:18.331984+00:00
-- url     : https://prove2.me/theorems/7479a746-ebc3-5010-958e-f183f0d352a2
-- title:
--   Aggregators between $\min(M_{-2},L_{-1/2})$ and $M_2$ are general-minimax
-- statement:
--   **A wide band of general-minimax aggregators.** Let $R_{\mathrm{Gen}}(f)$ be the worst-case expected squared regret over all binary-state information structures with unknown state values (Section 4.2). Its minimax value is $\tfrac14$ (Corollary 4.2). Suppose $f$ is Borel measurable and, for all $x_1,x_2\in[0,1]$,
--   $$\min\bigl\{M_{-2}(x_1,x_2),\,L_{-1/2}(x_1,x_2)\bigr\}\ \le\ f(x_1,x_2)\ \le\ M_2(x_1,x_2)=\sqrt{\frac{x_1^2+x_2^2}{2}},$$
--   where
--   $$M_{-2}=x_1x_2\sqrt{\frac{2}{x_1^2+x_2^2}}\qquad\text{and}\qquad L_{-1/2}=\frac{x_1x_2}{x_1+x_2-\sqrt{x_1x_2}} .$$
--   In other words, at each point $f$ lies above at least one of the two lower envelopes. Then
--   $$R_{\mathrm{Gen}}(f)=\tfrac14 .$$
--
--   This one band contains the earlier sandwiches $[M_{-2},A]$, $[L_{-1/2},A]$ and $[H,M_2]$, since $H\ge M_{-2}$. All three are certified by the same cubic multiplier. The band also allows measurable selections that switch between envelopes from point to point.
--
--   **Formalization Note** The lower bound is stated as a pointwise disjunction "$M_{-2}\le f$ or $L_{-1/2}\le f$", which is equivalent to $f\ge\min\{M_{-2},L_{-1/2}\}$.
-- source:
--   arXiv:2604.24517v2, Section 4.2 and Corollary 4.2 (p. 18-19): general information structures, minimax value 1/4

import Mathlib
import Definitions.hex_41.hex_36.Def_PriorAgnosticAgg_InfoClasses
universe u

namespace PriorAgnosticAgg
theorem RegGen_band_sandwich (f : ℝ → ℝ → ℝ) (hfm : Measurable (Function.uncurry f))
    (hsand : ∀ x₁ ∈ Set.Icc (0:ℝ) 1, ∀ x₂ ∈ Set.Icc (0:ℝ) 1,
      (x₁ * x₂ * Real.sqrt (2 / (x₁ ^ 2 + x₂ ^ 2)) ≤ f x₁ x₂ ∨
        x₁ * x₂ / (x₁ + x₂ - Real.sqrt (x₁ * x₂)) ≤ f x₁ x₂) ∧
      f x₁ x₂ ≤ Real.sqrt ((x₁ ^ 2 + x₂ ^ 2) / 2)) :
    RegGen.{u} f = ((1 / 4 : ℝ) : EReal) := by sorry
end PriorAgnosticAgg
