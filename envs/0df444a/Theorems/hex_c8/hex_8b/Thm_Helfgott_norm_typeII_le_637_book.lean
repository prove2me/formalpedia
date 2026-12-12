-- Prove2me | Theorems.hex_c8.hex_8b.Thm_Helfgott_norm_typeII_le_637_book
-- name    : Helfgott.norm_typeII_le_637_book
-- status  : Proved
-- author  : @Barry_Wu
-- created : 2026-12-12T02:50:33.320719+00:00
-- url     : https://prove2.me/theorems/c88bd3a2-b63f-5324-8fce-b210b696cd37
-- title:
--   Helfgott.norm_typeII_le_637_book
-- statement:
--   Reduction step in [H, (6.37)]: given a pointwise majorant W·G(W) of √S₁(√S₂+√S₃) over [V,x/U] and integrability of G, the total Type II sum satisfies |S_II| ≤ 4∫G.

import Mathlib
import Definitions.hex_63.hex_4c.Def_V2T33_TIIDefs2
import Definitions.hex_39.hex_a4.Def_TGRZ_TypeIDefs2

open Real MeasureTheory

namespace Helfgott

theorem norm_typeII_le_637_book (α : ℝ) {x : ℝ} (hx : 0 < x) {U V : ℕ} (hU : 1 ≤ U) (hV : 2 ≤ V)
    (hVU : (V : ℝ) ≤ x / U) {G : ℝ → ℝ} (hG : IntervalIntegrable G volume (V : ℝ) (x / U))
    (hbound : ∀ W ∈ Set.Icc (V : ℝ) (x / U),
      √(TernaryGoldbach.MinorArcs.S1 x U W) *
        (√(TernaryGoldbach.MinorArcs.S2 α x (max U (x / (2 * W))) (max V (W / 2)) W) +
        √((x / (2 * W) + 1) * (1.4262 ^ 2 * W))) ≤ W * G W) :
    ‖typeIIbook α x U V‖ ≤ 4 * ∫ W in (V : ℝ)..x / U, G W := by sorry

end Helfgott
