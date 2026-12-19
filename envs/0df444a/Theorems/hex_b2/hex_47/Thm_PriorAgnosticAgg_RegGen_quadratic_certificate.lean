-- Prove2me | Theorems.hex_b2.hex_47.Thm_PriorAgnosticAgg_RegGen_quadratic_certificate
-- name    : PriorAgnosticAgg.RegGen_quadratic_certificate
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T07:04:19.505586+00:00
-- url     : https://prove2.me/theorems/b2474eec-6171-5b9b-b709-18b24c8f3c02
-- title:
--   Quadratic certificate for general minimax optimality; the quadratic mean has $R_{\mathrm{Gen}}=\tfrac14$
-- statement:
--   **A quadratic sufficient condition for general minimax optimality.** Let $R_{\mathrm{Gen}}(f)$ be the worst-case expected squared regret of an aggregation function $f$ over all binary-state information structures with unknown state values (Section 4.2), whose minimax value is $\tfrac14$ (Corollary 4.2).
--
--   1. Let $f:[0,1]^2\to[0,1]$ be Borel measurable, and suppose that for all $x_1,x_2\in[0,1]$
--   $$f(x_1,x_2)^2\le\bigl(x_1-\tfrac14\bigr)^2+\bigl(x_2-\tfrac14\bigr)^2+\tfrac18,\qquad \bigl(1-f(x_1,x_2)\bigr)^2\le\bigl(x_1-\tfrac34\bigr)^2+\bigl(x_2-\tfrac34\bigr)^2+\tfrac18 .$$
--   Then $R_{\mathrm{Gen}}(f)=\tfrac14$.
--   2. In particular the quadratic mean is general-minimax:
--   $$R_{\mathrm{Gen}}\Bigl(\sqrt{\tfrac{x_1^2+x_2^2}{2}}\Bigr)=\tfrac14 .$$
--
--   Geometrically, the condition places $f(x)$ within distance $\sqrt{\lVert x-(\tfrac14,\tfrac14)\rVert^2+\tfrac18}$ of $0$ and within distance $\sqrt{\lVert x-(\tfrac34,\tfrac34)\rVert^2+\tfrac18}$ of $1$. Every $f$ squeezed between the arithmetic mean and the quadratic mean satisfies it; this covers all power means $M_p$ with $p\in[1,2]$. The condition forces $f(\tfrac12,\tfrac12)=\tfrac12$, consistent with the diagonal band of minimax aggregators.
--
--   **Formalization Note** `IsAggFn f` says $f$ maps $[0,1]^2$ into $[0,1]$; measurability of `Function.uncurry f` is the condition under which the regret (Lemma 2.1) is defined.
-- source:
--   arXiv:2604.24517v2, Section 4.2 and Corollary 4.2 (p. 19, minimax value 1/4 on general structures); Lemma 2.1 (p. 7, regret simplification)

import Mathlib
import Definitions.hex_41.hex_36.Def_PriorAgnosticAgg_InfoClasses
universe u

namespace PriorAgnosticAgg
theorem RegGen_quadratic_certificate :
    (∀ f : ℝ → ℝ → ℝ, IsAggFn f → Measurable (Function.uncurry f) →
      (∀ x₁ ∈ Set.Icc (0:ℝ) 1, ∀ x₂ ∈ Set.Icc (0:ℝ) 1,
        f x₁ x₂ ^ 2 ≤ (x₁ - 1 / 4) ^ 2 + (x₂ - 1 / 4) ^ 2 + 1 / 8 ∧
        (1 - f x₁ x₂) ^ 2 ≤ (x₁ - 3 / 4) ^ 2 + (x₂ - 3 / 4) ^ 2 + 1 / 8) →
      RegGen.{u} f = ((1 / 4 : ℝ) : EReal)) ∧
    RegGen.{u} (fun x₁ x₂ => Real.sqrt ((x₁ ^ 2 + x₂ ^ 2) / 2)) = ((1 / 4 : ℝ) : EReal) := by sorry
end PriorAgnosticAgg
