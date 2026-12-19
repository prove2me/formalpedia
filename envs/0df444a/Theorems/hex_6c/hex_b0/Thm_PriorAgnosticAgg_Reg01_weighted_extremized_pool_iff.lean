-- Prove2me | Theorems.hex_6c.hex_b0.Thm_PriorAgnosticAgg_Reg01_weighted_extremized_pool_iff
-- name    : PriorAgnosticAgg.Reg01_weighted_extremized_pool_iff
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T13:51:10.957643+00:00
-- url     : https://prove2.me/theorems/6cb0ceda-d839-554c-b836-02a5db1967fc
-- title:
--   Two-expert model: weighted extremized pool is minimax iff $k\le2$
-- statement:
--   **Two-expert model: weighted extremized pools.** Consider the paper's two-expert model with a binary state that is determined by the experts' joint information (Section 3), and let $R_{01}(f)$ be the worst-case expected squared regret of an aggregator $f$ in this model. Its minimax value is $\tfrac14$.
--
--   For a weight $w\in[0,1]$ and an exponent $k\ge0$ let
--   $$f_{w,k}(x_1,x_2)=\frac{A^k}{A^k+(1-A)^k},\qquad A=wx_1+(1-w)x_2 .$$
--   Then for every $w\in[0,1]$ and $k\ge0$,
--   $$R_{01}(f_{w,k})=\tfrac14\iff k\le2 .$$
--
--   This is the two-expert counterpart of the classification over general information structures. The threshold does not depend on the model or on the weights.
--
--   **Formalization Note** Powers are real powers (`Real.rpow`).
-- source:
--   arXiv:2604.24517v2, Section 3 (two experts, binary state revealed by the joint information) and Theorem 3.2: minimax value 1/4

import Mathlib
import Definitions.hex_41.hex_36.Def_PriorAgnosticAgg_InfoClasses
universe u

namespace PriorAgnosticAgg
theorem Reg01_weighted_extremized_pool_iff :
    ∀ w : ℝ, 0 ≤ w → w ≤ 1 → ∀ k : ℝ, 0 ≤ k →
      (Reg.{u} (fun x₁ x₂ => (w * x₁ + (1 - w) * x₂) ^ k /
          ((w * x₁ + (1 - w) * x₂) ^ k + (1 - (w * x₁ + (1 - w) * x₂)) ^ k))
        (fun I => I.θ₁ = 0 ∧ I.θ₂ = 1) = ((1 / 4 : ℝ) : EReal) ↔ k ≤ 2) := by sorry
end PriorAgnosticAgg
