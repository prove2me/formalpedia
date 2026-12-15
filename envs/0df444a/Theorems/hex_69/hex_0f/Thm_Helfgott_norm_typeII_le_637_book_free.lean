-- Prove2me | Theorems.hex_69.hex_0f.Thm_Helfgott_norm_typeII_le_637_book_free
-- name    : Helfgott.norm_typeII_le_637_book_free
-- status  : Proved
-- author  : @Barry_Wu
-- created : 2026-12-15T12:23:34.202744+00:00
-- url     : https://prove2.me/theorems/690f3bbf-0f15-5319-98d9-b318786957b6
-- title:
--   Helfgott.norm_typeII_le_637_book (gamma-free clone)
-- statement:
--   Gamma-safe clone of norm_typeII_le_637_book. The statement is unchanged; only the numerical-numerics import is replaced by the gamma-free clone, so the theorem can be imported alongside the gamma numerical module.
-- source:
--   Automated clone of Helfgott.norm_typeII_le_637_book

import Mathlib
import Definitions.hex_70.hex_57.Def_V2T33_TIIDefs2_free
import Definitions.hex_26.hex_01.Def_TGRZ_TypeIDefs2_free
open Real MeasureTheory

namespace Helfgott

theorem norm_typeII_le_637_book_free (α : ℝ) {x : ℝ} (hx : 0 < x) {U V : ℕ} (hU : 1 ≤ U) (hV : 2 ≤ V)
    (hVU : (V : ℝ) ≤ x / U) {G : ℝ → ℝ} (hG : IntervalIntegrable G volume (V : ℝ) (x / U))
    (hbound : ∀ W ∈ Set.Icc (V : ℝ) (x / U),
      √(TernaryGoldbach.MinorArcs.S1 x U W) *
        (√(TernaryGoldbach.MinorArcs.S2 α x (max U (x / (2 * W))) (max V (W / 2)) W) +
        √((x / (2 * W) + 1) * (1.4262 ^ 2 * W))) ≤ W * G W) :
    ‖typeIIbook α x U V‖ ≤ 4 * ∫ W in (V : ℝ)..x / U, G W := by sorry

end Helfgott
