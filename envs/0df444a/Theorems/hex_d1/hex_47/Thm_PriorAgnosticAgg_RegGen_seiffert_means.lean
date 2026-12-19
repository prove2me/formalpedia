-- Prove2me | Theorems.hex_d1.hex_47.Thm_PriorAgnosticAgg_RegGen_seiffert_means
-- name    : PriorAgnosticAgg.RegGen_seiffert_means
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T11:10:41.926506+00:00
-- url     : https://prove2.me/theorems/d1476cf8-cf10-5f28-abbc-aefc4fb2a9cf
-- title:
--   Seiffert means and the Neuman–Sándor mean are general-minimax
-- statement:
--   **Seiffert's means and the Neuman–Sándor mean are general-minimax.** Let $R_{\mathrm{Gen}}(f)$ be the worst-case expected squared regret over all binary-state information structures with unknown state values (Section 4.2). Its minimax value is $\tfrac14$ (Corollary 4.2). For $x_1\ne x_2$ in $[0,1]$ put $z=\frac{x_1-x_2}{x_1+x_2}\in[-1,1]$, and set each mean equal to $x_1$ on the diagonal. Define
--   $$P(x_1,x_2)=\frac{x_1-x_2}{2\arcsin z},\qquad T(x_1,x_2)=\frac{x_1-x_2}{2\arctan z},\qquad N\!S(x_1,x_2)=\frac{x_1-x_2}{2\,\operatorname{arsinh} z}.$$
--   These are Seiffert's first mean, Seiffert's second mean and the Neuman–Sándor mean. Then
--   $$R_{\mathrm{Gen}}(P)=R_{\mathrm{Gen}}(T)=R_{\mathrm{Gen}}(N\!S)=\tfrac14 .$$
--
--   All three are symmetric homogeneous means. They lie between the harmonic mean $H=\frac{2x_1x_2}{x_1+x_2}$ and the quadratic mean $M_2=\sqrt{(x_1^2+x_2^2)/2}$, so the result places three classical transcendental means inside the set of minimax aggregators.
-- source:
--   arXiv:2604.24517v2, Section 4.2 and Corollary 4.2 (p. 18-19): general information structures, minimax value 1/4; Seiffert means (H.-J. Seiffert 1993/1995), Neuman–Sándor mean (Math. Pannon. 2003)

import Mathlib
import Definitions.hex_41.hex_36.Def_PriorAgnosticAgg_InfoClasses
universe u

namespace PriorAgnosticAgg
theorem RegGen_seiffert_means :
    RegGen.{u} (fun x₁ x₂ => if x₁ = x₂ then x₁ else
        (x₁ - x₂) / (2 * Real.arcsin ((x₁ - x₂) / (x₁ + x₂)))) = ((1 / 4 : ℝ) : EReal) ∧
    RegGen.{u} (fun x₁ x₂ => if x₁ = x₂ then x₁ else
        (x₁ - x₂) / (2 * Real.arctan ((x₁ - x₂) / (x₁ + x₂)))) = ((1 / 4 : ℝ) : EReal) ∧
    RegGen.{u} (fun x₁ x₂ => if x₁ = x₂ then x₁ else
        (x₁ - x₂) / (2 * Real.arsinh ((x₁ - x₂) / (x₁ + x₂)))) = ((1 / 4 : ℝ) : EReal) := by sorry
end PriorAgnosticAgg
