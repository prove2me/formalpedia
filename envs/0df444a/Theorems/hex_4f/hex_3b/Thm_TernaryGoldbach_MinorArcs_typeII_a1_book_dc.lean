-- Prove2me | Theorems.hex_4f.hex_3b.Thm_TernaryGoldbach_MinorArcs_typeII_a1_book_dc
-- name    : TernaryGoldbach.MinorArcs.typeII_a1_book_dc
-- status  : Open
-- author  : @Barry_Wu
-- created : 2026-12-14T11:56:06.587048+00:00
-- url     : https://prove2.me/theorems/4f3bb066-00d8-598b-9a6b-2b73e01ba447
-- title:
--   a1 direct clean
-- statement:
--   a1 direct clean via TG27C3Pub.
-- source:
--   calr3/ternary-goldbach

import Mathlib
import Definitions.hex_aa.hex_6c.Def_ABCleanBridgeV5
open Real
open scoped BigOperators Classical

namespace TernaryGoldbach.MinorArcs
theorem typeII_a1_book_dc {α δ T : ℝ} {a : ℤ} {q : ℕ} (hT : 6e6 ≤ T)
    (h : Approx2 α (T ^ 3) δ a q (Q2 T)) (hq : T / 6 < q) (hq16 : 16 * (q : ℝ) ≤ T ^ 3 / U2 T) :
    ‖Helfgott.typeII (α : AddCircle (1 : ℝ)) (T ^ 3) (U2 T) (V2 T)‖ ≤
      (√(12 * a1F0 (Real.log T) * a1X0 (Real.log T) * a1B0 (Real.log T)) + a1SEC (Real.log T)) * (T ^ 2 * √T) := by sorry
end TernaryGoldbach.MinorArcs
