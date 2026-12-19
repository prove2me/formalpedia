-- Prove2me | Theorems.hex_84.hex_85.Thm_PriorAgnosticAgg_RegGen_weighted_power_mean_uniform_iff
-- name    : PriorAgnosticAgg.RegGen_weighted_power_mean_uniform_iff
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T11:55:01.511781+00:00
-- url     : https://prove2.me/theorems/8485ea40-8919-56d0-9fcf-562cc857f5ce
-- title:
--   Weighted power means minimax for every weight iff $p\le4$ ($p\ge1$)
-- statement:
--   **Weighted power means: the uniform-in-weight range is exactly $1\le p\le4$.** Let $R_{\mathrm{Gen}}(f)$ be the worst-case expected squared regret of an aggregation function $f$ over all binary-state information structures (Section 4.2). Its minimax value is $\tfrac14$ (Corollary 4.2). For $w\in[0,1]$ and $p\ge1$ let
--   $$M_{p,w}(x_1,x_2)=\bigl(w\,x_1^p+(1-w)\,x_2^p\bigr)^{1/p}.$$
--   Then
--   $$R_{\mathrm{Gen}}(M_{p,w})=\tfrac14\ \text{ for every } w\in[0,1]\quad\Longleftrightarrow\quad p\le4 .$$
--
--   So among weighted power means with exponent at least $1$, those that are minimax-optimal whatever weight is put on each expert are exactly the exponents $1\le p\le4$.
--
--   **Formalization Note.** Lean's power `^` with real exponent is `Real.rpow`.
-- source:
--   arXiv:2604.24517v2, Section 4.2 and Corollary 4.2 (p. 18-19): general information structures, minimax value 1/4

import Mathlib
import Definitions.hex_41.hex_36.Def_PriorAgnosticAgg_InfoClasses
universe u

namespace PriorAgnosticAgg
theorem RegGen_weighted_power_mean_uniform_iff (p : ℝ) (hp : 1 ≤ p) :
    (∀ w ∈ Set.Icc (0:ℝ) 1,
      RegGen.{u} (fun x₁ x₂ => (w * x₁ ^ p + (1 - w) * x₂ ^ p) ^ (1 / p)) = ((1 / 4 : ℝ) : EReal))
      ↔ p ≤ 4 := by sorry
end PriorAgnosticAgg
