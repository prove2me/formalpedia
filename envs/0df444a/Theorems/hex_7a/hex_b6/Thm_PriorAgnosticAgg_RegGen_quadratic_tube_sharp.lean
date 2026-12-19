-- Prove2me | Theorems.hex_7a.hex_b6.Thm_PriorAgnosticAgg_RegGen_quadratic_tube_sharp
-- name    : PriorAgnosticAgg.RegGen_quadratic_tube_sharp
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T12:11:23.5088+00:00
-- url     : https://prove2.me/theorems/7ab67c78-b2f1-53c3-ae03-ece0db64c800
-- title:
--   Quadratic tube constant is at most $0.63$: $A\pm\kappa(x_1-x_2)^2$ fails for $\kappa\ge0.63$
-- statement:
--   **The quadratic tube around the arithmetic mean cannot be widened past $0.63$.** Let $R_{\mathrm{Gen}}(f)$ be the worst-case expected squared regret over all binary-state information structures (Section 4.2), with minimax value $\tfrac14$ (Corollary 4.2). Let $A(x)=(x_1+x_2)/2$. For every $\kappa\ge\tfrac{63}{100}$,
--   $$R_{\mathrm{Gen}}\bigl(A+\kappa(x_1-x_2)^2\bigr)>\tfrac14\qquad\text{and}\qquad R_{\mathrm{Gen}}\bigl(A-\kappa(x_1-x_2)^2\bigr)>\tfrac14 .$$
--
--   Every measurable aggregator with $|f-A|\le\tfrac25(x_1-x_2)^2$ is general-minimax (the quadratic tube theorem). This result shows that the best constant $\kappa^\star$ in such a tube criterion satisfies
--   $$\tfrac25\le\kappa^\star\le\tfrac{63}{100}.$$
--   Numerically (linear programming over all structures, and the boundary test optimized over $y$), $A+\kappa(x_1-x_2)^2$ is minimax exactly up to $\kappa\approx0.6277$.
-- source:
--   arXiv:2604.24517v2, Section 4.2 and Corollary 4.2 (p. 18-19): general information structures, minimax value 1/4, hard instance with Theta = {0,1}

import Mathlib
import Definitions.hex_41.hex_36.Def_PriorAgnosticAgg_InfoClasses
universe u

namespace PriorAgnosticAgg
theorem RegGen_quadratic_tube_sharp (κ : ℝ) (hκ : 63 / 100 ≤ κ) :
    ((1 / 4 : ℝ) : EReal) < RegGen.{u} (fun x₁ x₂ => (x₁ + x₂) / 2 + κ * (x₁ - x₂) ^ 2) ∧
    ((1 / 4 : ℝ) : EReal) < RegGen.{u} (fun x₁ x₂ => (x₁ + x₂) / 2 - κ * (x₁ - x₂) ^ 2) := by sorry
end PriorAgnosticAgg
