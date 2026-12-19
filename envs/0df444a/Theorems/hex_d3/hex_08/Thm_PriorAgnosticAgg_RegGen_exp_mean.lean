-- Prove2me | Theorems.hex_d3.hex_08.Thm_PriorAgnosticAgg_RegGen_exp_mean
-- name    : PriorAgnosticAgg.RegGen_exp_mean
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T11:00:24.449185+00:00
-- url     : https://prove2.me/theorems/d308485b-257c-546d-9df4-749cf28df885
-- title:
--   Exponential means $M_k$, $0<|k|\le6$, are general-minimax
-- statement:
--   **Exponential means with $0<|k|\le6$ are general-minimax.** Let $R_{\mathrm{Gen}}(f)$ be the worst-case expected squared regret over all binary-state information structures with unknown state values (Section 4.2). Its minimax value is $\tfrac14$ (Corollary 4.2). For every real $k$ with $0<|k|\le6$, the exponential (quasi-arithmetic) mean
--   $$M_k(x_1,x_2)=\frac1k\log\frac{e^{kx_1}+e^{kx_2}}2\qquad(k\ne0)$$
--   satisfies
--   $$R_{\mathrm{Gen}}(M_k)=\tfrac14 .$$
--
--   The family $M_k$ interpolates between the arithmetic mean ($k\to0$) and $\max$ / $\min$ ($k\to\pm\infty$). This places a whole one-parameter family of smooth non-polynomial aggregators inside the set of minimax aggregators. Numerically the window is essentially sharp: $R_{\mathrm{Gen}}(M_{\pm6.05})>\tfrac14$.
-- source:
--   arXiv:2604.24517v2, Section 4.2 and Corollary 4.2 (p. 18-19): general information structures, minimax value 1/4

import Mathlib
import Definitions.hex_41.hex_36.Def_PriorAgnosticAgg_InfoClasses
universe u

namespace PriorAgnosticAgg
theorem RegGen_exp_mean (k : ℝ) (hk0 : k ≠ 0) (hk : |k| ≤ 6) :
    RegGen.{u} (fun x₁ x₂ => Real.log ((Real.exp (k * x₁) + Real.exp (k * x₂)) / 2) / k)
      = ((1 / 4 : ℝ) : EReal) := by sorry
end PriorAgnosticAgg
