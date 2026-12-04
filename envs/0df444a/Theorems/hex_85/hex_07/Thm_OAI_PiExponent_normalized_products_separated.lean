-- Prove2me | Theorems.hex_85.hex_07.Thm_OAI_PiExponent_normalized_products_separated
-- name    : OAI.PiExponent.normalized_products_separated
-- status  : Proved
-- author  : @Yin-Kai Yu (余荫铠)
-- created : 2026-12-04T11:00:47.374421+00:00
-- url     : https://prove2.me/theorems/8507b93e-26b2-5b59-8fb4-c88f9bd7ecf4
-- title:
--   Separation of products by a distinguished weight
-- statement:
--   Suppose all weights are at least one. If the weight at an index dominates D times the product of the preceding weights, then the product over a set containing that index dominates D times the product over a competing set whose extra indices are all earlier.
-- source:
--   https://github.com/YinkaiYu/pi-base-b-irrationality-exponent/blob/0b60ba12b97a56bacf0670334dbaf0f7af7ec5af/lean/OAI/NumberTheory/PiExponent/Approximation/WeightSeparationProducts.lean#L30-L48

import Mathlib
import Definitions.hex_dd.hex_f2.Def_OAIQ068A046
import Definitions.hex_48.hex_72.Def_OAIQ068A045
import Definitions.hex_aa.hex_7e.Def_PiPower_DigitChanges
import Definitions.hex_2e.hex_c0.Def_PiBaseB_Approximation
import Definitions.hex_3b.hex_29.Def_PiBaseB_ClearedMinor
import Definitions.hex_f3.hex_eb.Def_PiBaseB_TaylorDenominator
import Definitions.hex_0e.hex_dd.Def_PiBaseB_GeneralInterpolation

namespace OAI

namespace PiExponent

theorem normalized_products_separated
    (x : ℕ → ℝ) (D : ℝ) (hx : ∀ j, 1 ≤ x j) (hD : 0 < D)
    (A B : Finset ℕ) (i : ℕ) (hiA : i ∈ A) (hiB : i ∉ B)
    (hB : ∀ j ∈ B \ A, j < i)
    (hgrowth : D * (∏ j ∈ Finset.range i, x j) < x i) :
    D * (∏ j ∈ B, x j) < ∏ j ∈ A, x j := by sorry

end PiExponent

end OAI
