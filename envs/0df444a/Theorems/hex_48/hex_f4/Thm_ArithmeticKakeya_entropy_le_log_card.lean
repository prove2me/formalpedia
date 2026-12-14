-- Prove2me | Theorems.hex_48.hex_f4.Thm_ArithmeticKakeya_entropy_le_log_card
-- name    : ArithmeticKakeya.entropy_le_log_card
-- status  : Proved
-- author  : @LG
-- created : 2026-12-14T17:52:42.097585+00:00
-- url     : https://prove2.me/theorems/48f4cabb-2978-5b76-89a8-42cfc92b0403
-- title:
--   Structure — entropy bounded by log of support size
-- statement:
--   For a probability mass function weight, the Shannon entropy of output is at most the logarithm of the number of distinct output values (the maximum-entropy bound, attained by the uniform distribution on the support). A basic provable property.
-- source:
--   https://lefttosolve.com/p/aist-arithmetic-kakeya-conjecture ; https://github.com/lefttosolve2/open-math-agents/blob/main/statements/aist-arithmetic-kakeya-conjecture.lean

import Mathlib
import Definitions.hex_df.hex_2b.Def_ArithmeticKakeya_Defs

namespace ArithmeticKakeya
open scoped BigOperators Classical
theorem entropy_le_log_card {n : ℕ} (weight output : Fin n → ℝ)
    (hw : ∀ i, 0 ≤ weight i) (hsum : ∑ i, weight i = 1) :
    entropy weight output ≤ Real.log ((Finset.univ.image output).card : ℝ) := by sorry
end ArithmeticKakeya
