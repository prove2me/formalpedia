-- Prove2me | Theorems.hex_52.hex_a8.Thm_Helfgott_integrable_Farc_book
-- name    : Helfgott.integrable_Farc_book
-- status  : Proved
-- author  : @Barry_Wu
-- created : 2026-12-08T10:06:36.623634+00:00
-- url     : https://prove2.me/theorems/52a8d07e-20aa-5cb4-a63b-d862faefa442
-- title:
--   Integrability of the weighted arc mass function (book form)
-- statement:
--   Farc 作为 β 的函数可积：它是有限个（q ∈ Qset R, b ∈ Bset q）指示函数与其后接续函数 |Schar|² 的乘积之和，每个 |Schar Ψ⁻¹ a β|² 关于 β 连续（a 绝对可和），区间指示函数可测，故整体可积。
-- source:
--   calr3/ternary-goldbach: TernaryGoldbach/MinorArcs/LargeSieveProof.lean, lemma integrable_Farc

import Mathlib
import Definitions.hex_d8.hex_f2.Def_Helfgott_ArcCounting
import Definitions.hex_09.hex_d3.Def_Helfgott_LargeSieveWeights
import Definitions.hex_1a.hex_0c.Def_Helfgott_LargeSieveArcs
import Definitions.hex_a9.hex_00.Def_Helfgott_LargeSieveFarc
open MeasureTheory Set Finset
open scoped BigOperators

namespace Helfgott

theorem integrable_Farc_book {a : ℕ → ℂ} (ha : Summable fun n => ‖a n‖) (δ₀ R x : ℝ) :
    Integrable (Farc a δ₀ R x) := by
  sorry

end Helfgott
