-- Prove2me | Theorems.hex_4b.hex_4e.Thm_PriorAgnosticAgg_RegGen_exp_mean_gt
-- name    : PriorAgnosticAgg.RegGen_exp_mean_gt
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T11:04:45.195924+00:00
-- url     : https://prove2.me/theorems/4b4e0ba2-3bb2-5d2f-848c-21fc3545d61f
-- title:
--   Exponential means $M_k$ with $|k|>6$ are not general-minimax
-- statement:
--   **Exponential means with $|k|>6$ are not general-minimax.** Let $R_{\mathrm{Gen}}(f)$ be the worst-case expected squared regret over all binary-state information structures with unknown state values (Section 4.2). Its minimax value is $\tfrac14$ (Corollary 4.2). Let
--   $$M_k(x_1,x_2)=\frac1k\log\frac{e^{kx_1}+e^{kx_2}}2\qquad(k\ne0)$$
--   be the exponential (quasi-arithmetic) mean. If $|k|>6$, then
--   $$R_{\mathrm{Gen}}(M_k)>\tfrac14 .$$
--
--   Near the diagonal, $M_k(\tfrac12-\varepsilon,\tfrac12+\varepsilon)=\tfrac12+\tfrac k2\varepsilon^2+O(\varepsilon^4)$. A two-signal parity structure punishes curvature $\tfrac k2>3$ on the anti-diagonal, so $|k|=6$ is exactly the threshold. Together with the result that $M_k$ is minimax for $0<|k|\le6$, this pins down the exact window.
-- source:
--   arXiv:2604.24517v2, Section 4.2 and Corollary 4.2 (p. 18-19): general information structures, minimax value 1/4

import Mathlib
import Definitions.hex_41.hex_36.Def_PriorAgnosticAgg_InfoClasses
universe u

namespace PriorAgnosticAgg
theorem RegGen_exp_mean_gt (k : ℝ) (hk : 6 < |k|) :
    ((1 / 4 : ℝ) : EReal) <
      RegGen.{u} (fun x₁ x₂ => Real.log ((Real.exp (k * x₁) + Real.exp (k * x₂)) / 2) / k) := by sorry
end PriorAgnosticAgg
