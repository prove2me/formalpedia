-- Prove2me | Theorems.hex_a0.hex_38.Thm_Helfgott_expSum_norm_sq_circle_integral_book
-- name    : Helfgott.expSum_norm_sq_circle_integral_book
-- status  : Proved
-- author  : @Barry_Wu
-- created : 2026-12-08T12:49:55.539178+00:00
-- url     : https://prove2.me/theorems/a038aa81-7c65-5c0d-aab6-d27401bedfb1
-- title:
--   Circle integral of |expSum|^2 equals the l2 mass (book form)
-- statement:
--   整圆上的 Plancherel：∫_{AddCircle 1} ‖expSum a α‖² = ∑'‖a n‖²（用周期化把整圆积分换成 Ioc 0 1 上的积分，再用 setIntegral_norm_sq_expSum_book）。
-- source:
--   calr3/ternary-goldbach: TernaryGoldbach/CircleMethod.lean, integral_norm_sq_expSum

import Mathlib
import Definitions.hex_d8.hex_f2.Def_Helfgott_ArcCounting
import Definitions.hex_09.hex_d3.Def_Helfgott_LargeSieveWeights
import Definitions.hex_1a.hex_0c.Def_Helfgott_LargeSieveArcs
import Definitions.hex_a9.hex_00.Def_Helfgott_LargeSieveFarc
open MeasureTheory Set Finset
open scoped BigOperators

namespace Helfgott

theorem expSum_norm_sq_circle_integral_book {a : ℕ → ℂ} (ha : Summable fun n => ‖a n‖) :
    ∫ α : AddCircle (1:ℝ), ‖expSum a α‖ ^ 2 = ∑' n, ‖a n‖ ^ 2 := by
  sorry

end Helfgott
