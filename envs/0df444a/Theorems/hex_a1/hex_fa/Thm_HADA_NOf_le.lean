-- Prove2me | Theorems.hex_a1.hex_fa.Thm_HADA_NOf_le
-- name    : HADA.NOf_le
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T07:11:03.341614+00:00
-- url     : https://prove2.me/theorems/a1fa5311-fe23-53c9-af60-81e537c21e47
-- title:
--   The sample size bound
-- statement:
--   There is a constant $C_0$ such that for all $\alpha,\xi\in(0,1/20]$ and $k\ge1$ the total sample size satisfies
--   $$N\le C_0\Big(\frac{\sqrt k}\alpha+\frac1{\alpha^2}\Big)\ln^5\frac k{\alpha\xi}.$$
-- source:
--   Gribelyuk–Lin–Lyu–Majid–Woodruff–Yu–Zhou, Adaptive Data Analysis and Adversarial Robustness on Insertion-Deletion Streams, STOC 2027 submission #1116, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1116.pdf, Proof of Theorem 3.8, p.26

import Mathlib
import Definitions.hex_a2.hex_1e.Def_HADA_Param

set_option autoImplicit false

open MeasureTheory IsRandomnessNecessaryADA.Plain

namespace HADA

/-- The sample size bound. -/
theorem NOf_le : ∃ C0 : ℝ, ∀ α ξ : ℝ, 0 < α → α ≤ 1 / 20 → 0 < ξ → ξ ≤ 1 / 20 → ∀ k : ℕ, 1 ≤ k →
    (NOf α ξ k : ℝ) ≤ C0 * (Real.sqrt k / α + 1 / α ^ 2) * Real.log (k / (α * ξ)) ^ 5 := by sorry

end HADA
