-- Prove2me | Theorems.hex_bd.hex_20.Thm_PriorAgnosticAgg_RegGen_one_sided_quadratic_threshold
-- name    : PriorAgnosticAgg.RegGen_one_sided_quadratic_threshold
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T12:22:40.526619+00:00
-- url     : https://prove2.me/theorems/bd204515-b47b-57d3-918c-b3dc5d67c986
-- title:
--   $\min(1,A+\kappa(x_1-x_2)^2)$ is minimax for $\kappa\le0.62$, not for $\kappa\ge0.63$
-- statement:
--   **Near-sharp threshold for quadratic perturbations of the arithmetic mean.** Let $R_{\mathrm{Gen}}(f)$ be the worst-case expected squared regret over all binary-state information structures (Section 4.2), with minimax value $\tfrac14$ (Corollary 4.2). For $\kappa\ge0$ let
--   $$f_\kappa(x_1,x_2)=\min\Bigl\{1,\ \frac{x_1+x_2}2+\kappa(x_1-x_2)^2\Bigr\}.$$
--   Then
--
--   1. $R_{\mathrm{Gen}}(f_\kappa)=\tfrac14$ for $0\le\kappa\le\tfrac{31}{50}=0.62$;
--   2. $R_{\mathrm{Gen}}(f_\kappa)>\tfrac14$ for $\kappa\ge\tfrac{63}{100}=0.63$.
--
--   The threshold $\kappa^\star$ beyond which pushing the arithmetic mean towards the more extreme report stops being minimax-optimal therefore lies in $[0.62,0.63]$. Numerically it is $\kappa^\star\approx0.6277$, where the obstruction is a structure in which one expert is sometimes certain that the state is $0$.
-- source:
--   arXiv:2604.24517v2, Section 4.2 and Corollary 4.2 (p. 18-19): general information structures, minimax value 1/4

import Mathlib
import Definitions.hex_41.hex_36.Def_PriorAgnosticAgg_InfoClasses
universe u

namespace PriorAgnosticAgg
theorem RegGen_one_sided_quadratic_threshold (κ : ℝ) (hκ0 : 0 ≤ κ) :
    (κ ≤ 31 / 50 →
      RegGen.{u} (fun x₁ x₂ => min 1 ((x₁ + x₂) / 2 + κ * (x₁ - x₂) ^ 2)) = ((1 / 4 : ℝ) : EReal)) ∧
    (63 / 100 ≤ κ →
      ((1 / 4 : ℝ) : EReal) < RegGen.{u} (fun x₁ x₂ => min 1 ((x₁ + x₂) / 2 + κ * (x₁ - x₂) ^ 2))) := by sorry
end PriorAgnosticAgg
