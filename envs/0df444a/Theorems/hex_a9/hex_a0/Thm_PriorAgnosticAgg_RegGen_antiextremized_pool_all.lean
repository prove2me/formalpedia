-- Prove2me | Theorems.hex_a9.hex_a0.Thm_PriorAgnosticAgg_RegGen_antiextremized_pool_all
-- name    : PriorAgnosticAgg.RegGen_antiextremized_pool_all
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T13:35:13.555811+00:00
-- url     : https://prove2.me/theorems/a9a0ea58-03c3-5689-9732-db58b8567ba3
-- title:
--   Shrunk pools $A^k/(A^k+(1-A)^k)$, $0\le k\le1$, are minimax
-- statement:
--   **Every shrunk pool of the average is minimax.** For an exponent $k\ge0$ let
--   $$t_k(A)=\frac{A^k}{A^k+(1-A)^k},\qquad A=\frac{x_1+x_2}2 ,$$
--   be the (anti-)extremized linear pool of two forecasts $x_1,x_2\in[0,1]$. Let $R_{\mathrm{Gen}}$ be the worst-case expected squared regret over all binary-state information structures (Section 4.2), whose minimax value is $\tfrac14$ (Corollary 4.2).
--
--   For every $0\le k\le1$,
--   $$R_{\mathrm{Gen}}\bigl(t_k\bigr)=\tfrac14 .$$
--
--   The case $k=1$ is the simple average and $k=0$ is the constant forecast $\tfrac12$. For $0<k<1$ the pool shrinks the average toward $\tfrac12$, yet stays arbitrarily steep near the endpoints as $k\to0$.
--
--   **Formalization Note** Powers are real powers (`Real.rpow`), so $0^0=1$, and $t_0\equiv\tfrac12$.
-- source:
--   arXiv:2604.24517v2, Section 4.2 and Corollary 4.2 (p. 18-19): general information structures, minimax value 1/4

import Mathlib
import Definitions.hex_41.hex_36.Def_PriorAgnosticAgg_InfoClasses
universe u

namespace PriorAgnosticAgg
theorem RegGen_antiextremized_pool_all :
    ∀ k : ℝ, 0 ≤ k → k ≤ 1 →
      RegGen.{u} (fun x₁ x₂ => ((x₁ + x₂) / 2) ^ k / (((x₁ + x₂) / 2) ^ k + (1 - (x₁ + x₂) / 2) ^ k))
        = ((1 / 4 : ℝ) : EReal) := by sorry
end PriorAgnosticAgg
