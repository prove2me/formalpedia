-- Prove2me | Theorems.hex_91.hex_2b.Thm_TernaryGoldbach_MinorArcs_typeII_a1_book_hnb2
-- name    : TernaryGoldbach.MinorArcs.typeII_a1_book_hnb2
-- status  : Open
-- author  : @Barry_Wu
-- created : 2026-12-14T14:08:15.114539+00:00
-- url     : https://prove2.me/theorems/912bf772-49b2-51c1-8ca5-65e25f25a903
-- title:
--   a1 book hnb
-- statement:
--   a1 typeII on HelfNumericBase4 with clean 638.
-- source:
--   calr3/ternary-goldbach

import Mathlib
import Definitions.hex_87.hex_ae.Def_HelfA1Coef3
import Theorems.hex_e2.hex_10.Thm_TernaryGoldbach_MinorArcs_typeII_638_book_probe_clean
open MeasureTheory
open Real
open scoped BigOperators Classical
open TernaryGoldbach.MinorArcs

namespace TernaryGoldbach.MinorArcs
theorem typeII_a1_book_hnb2 {α δ T : ℝ} {a : ℤ} {q : ℕ} (hT : 6e6 ≤ T)
    (h : Approx2 α (T ^ 3) δ a q (Q2 T)) (hq : T / 6 < q) (hq16 : 16 * (q : ℝ) ≤ T ^ 3 / U2 T) :
    ‖Helfgott.typeII (α : AddCircle (1 : ℝ)) (T ^ 3) (U2 T) (V2 T)‖ ≤
      (√(12 * a1F0 (Real.log T) * a1X0 (Real.log T) * a1B0 (Real.log T)) + a1SEC (Real.log T)) * (T ^ 2 * √T) := by sorry
end TernaryGoldbach.MinorArcs
