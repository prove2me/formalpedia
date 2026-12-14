-- Prove2me | Theorems.hex_ba.hex_40.Thm_TernaryGoldbach_MinorArcs_typeII_a1_book_v12all
-- name    : TernaryGoldbach.MinorArcs.typeII_a1_book_v12all
-- status  : Proved
-- author  : @Barry_Wu
-- created : 2026-12-14T09:05:31.984431+00:00
-- url     : https://prove2.me/theorems/ba400367-9fac-5e1a-96ee-5670c51ece56
-- title:
--   a1 v12all
-- statement:
--   a1 unified on V12 bridge.
-- source:
--   calr3/ternary-goldbach

import Mathlib
import Definitions.hex_8f.hex_86.Def_ABCleanBridgeV12
open MeasureTheory
open Real
open scoped BigOperators Classical

namespace TernaryGoldbach.MinorArcs
theorem typeII_a1_book_v12all {α δ T : ℝ} {a : ℤ} {q : ℕ} (hT : 6e6 ≤ T)
    (h : Approx2 α (T ^ 3) δ a q (Q2 T)) (hq : T / 6 < q) (hq16 : 16 * (q : ℝ) ≤ T ^ 3 / U2 T) :
    ‖Helfgott.typeII (α : AddCircle (1 : ℝ)) (T ^ 3) (U2 T) (V2 T)‖ ≤
      (√(12 * a1F0 (Real.log T) * a1X0 (Real.log T) * a1B0 (Real.log T)) + a1SEC (Real.log T)) * (T ^ 2 * √T) := by sorry
end TernaryGoldbach.MinorArcs
