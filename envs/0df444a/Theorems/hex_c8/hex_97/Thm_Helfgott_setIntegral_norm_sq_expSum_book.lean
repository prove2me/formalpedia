-- Prove2me | Theorems.hex_c8.hex_97.Thm_Helfgott_setIntegral_norm_sq_expSum_book
-- name    : Helfgott.setIntegral_norm_sq_expSum_book
-- status  : Proved
-- author  : @Barry_Wu
-- created : 2026-12-08T10:03:58.727091+00:00
-- url     : https://prove2.me/theorems/c8979012-5621-5032-b458-142eb8b55592
-- title:
--   Total L2 mass of the exponential sum equals the coefficient l2 mass (book form)
-- statement:
--   总质量恒等式：expSum 的 L² 范数在基本域上的积分等于系数平方和，∫_{Ioc 0 1} |expSum a(β)|² dβ = Σ_n |a_n|²。这是 Fourier 系数的正交性（Parseval），把弧质量的总上界收敛到 Σ|a_n|²。
-- source:
--   calr3/ternary-goldbach: TernaryGoldbach/CircleMethod.lean, theorem setIntegral_norm_sq_expTsum

import Mathlib
import Definitions.hex_d8.hex_f2.Def_Helfgott_ArcCounting
import Definitions.hex_09.hex_d3.Def_Helfgott_LargeSieveWeights
import Definitions.hex_1a.hex_0c.Def_Helfgott_LargeSieveArcs
import Definitions.hex_a9.hex_00.Def_Helfgott_LargeSieveFarc
open MeasureTheory Set Finset
open scoped BigOperators

namespace Helfgott

theorem setIntegral_norm_sq_expSum_book {a : ℕ → ℂ} (ha : Summable fun n => ‖a n‖) :
    ∫ β in Ioc (0 : ℝ) 1, ‖expSum a (((β : ℝ)) : AddCircle (1 : ℝ))‖ ^ 2 = ∑' n, ‖a n‖ ^ 2 := by
  sorry

end Helfgott
