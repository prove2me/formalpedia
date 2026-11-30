-- Prove2me | Theorems.hex_d9.hex_7c.Thm_NullConeCap_regulator_norm_diverges
-- name    : NullConeCap.regulator_norm_diverges
-- status  : Proved
-- author  : @scuba8684
-- created : 2026-11-28T09:19:47.696057+00:00
-- url     : https://prove2.me/theorems/d97c86d1-b10b-5da5-a17a-4cb27674a823
-- title:
--   Divergence of a regulator norm with fixed-column recovery and a positive floor
-- statement:
--   Let $I$ be infinite and let $v_{a,i}\to v_i$ along a filter, in norm for each fixed $i\in I$. Suppose $\|v_i\|^2\geq m>0$ for every $i$, and a real quantity $Z_a$ bounds every finite sum of regulated squared norms,
--
--   $$
--   \sum_{i\in P}\|v_{a,i}\|^2\leq Z_a\qquad\text{for all finite }P\subset I.
--   $$
--
--   Then $Z_a\to+\infty$ along the filter. The criterion applies when fixed columns recover a limiting family with a common positive floor.
-- source:
--   Original Prove2Me regulator limit motivated by Venkatesa Chandrasekaran, An algebraic quantization of gravity from the null cone, Eq. (5.25), https://arxiv.org/html/2611.34924v1#S5.E25.

import Mathlib.Analysis.Normed.Group.Continuity
import Mathlib.Order.Filter.AtTopBot.Finset
import Mathlib.Tactic.Linarith
open Filter
open scoped Topology

theorem NullConeCap.regulator_norm_diverges {ι κ E : Type*} [NormedAddCommGroup E]  [Infinite ι] {F : Filter κ}
    (column : κ → ι → E) (exactColumn : ι → E) (normSq : κ → ℝ) {m : ℝ}
    (hm : 0 < m) (floor : ∀ i, m ≤ ‖exactColumn i‖ ^ 2)
    (fixed : ∀ i, Tendsto (fun a => column a i) F (𝓝 (exactColumn i)))
    (dominates : ∀ a (P : Finset ι), ∑ i ∈ P, ‖column a i‖ ^ 2 ≤ normSq a) :
    Tendsto normSq F atTop := by sorry
