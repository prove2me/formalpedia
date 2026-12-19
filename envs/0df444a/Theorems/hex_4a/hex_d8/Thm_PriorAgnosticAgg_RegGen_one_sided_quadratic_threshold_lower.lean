-- Prove2me | Theorems.hex_4a.hex_d8.Thm_PriorAgnosticAgg_RegGen_one_sided_quadratic_threshold_lower
-- name    : PriorAgnosticAgg.RegGen_one_sided_quadratic_threshold_lower
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T12:24:21.641611+00:00
-- url     : https://prove2.me/theorems/4ad85582-82f4-5f3c-abf8-a7771d56131b
-- title:
--   $\max(0,A-\kappa(x_1-x_2)^2)$ is minimax for $\kappa\le0.62$, not for $\kappa\ge0.63$
-- statement:
--   **Near-sharp threshold for shading the mean towards the centre.** Let $R_{\mathrm{Gen}}(f)$ be the worst-case expected squared regret over all binary-state information structures (Section 4.2), with minimax value $\tfrac14$ (Corollary 4.2). For $\kappa\ge0$ let
--   $$g_\kappa(x_1,x_2)=\max\Bigl\{0,\ \frac{x_1+x_2}2-\kappa(x_1-x_2)^2\Bigr\}.$$
--   Then
--
--   1. $R_{\mathrm{Gen}}(g_\kappa)=\tfrac14$ for $0\le\kappa\le\tfrac{31}{50}$;
--   2. $R_{\mathrm{Gen}}(g_\kappa)>\tfrac14$ for $\kappa\ge\tfrac{63}{100}$.
--
--   This is the mirror image of the threshold for $\min\{1,A+\kappa(x_1-x_2)^2\}$. The obstruction is now a structure in which one expert is sometimes certain that the state is $1$.
-- source:
--   arXiv:2604.24517v2, Section 4.2 and Corollary 4.2 (p. 18-19): general information structures, minimax value 1/4

import Mathlib
import Definitions.hex_41.hex_36.Def_PriorAgnosticAgg_InfoClasses
universe u

namespace PriorAgnosticAgg
theorem RegGen_one_sided_quadratic_threshold_lower (κ : ℝ) (hκ0 : 0 ≤ κ) :
    (κ ≤ 31 / 50 →
      RegGen.{u} (fun x₁ x₂ => max 0 ((x₁ + x₂) / 2 - κ * (x₁ - x₂) ^ 2)) = ((1 / 4 : ℝ) : EReal)) ∧
    (63 / 100 ≤ κ →
      ((1 / 4 : ℝ) : EReal) < RegGen.{u} (fun x₁ x₂ => max 0 ((x₁ + x₂) / 2 - κ * (x₁ - x₂) ^ 2))) := by sorry
end PriorAgnosticAgg
