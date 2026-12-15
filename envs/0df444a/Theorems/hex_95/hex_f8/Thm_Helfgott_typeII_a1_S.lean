-- Prove2me | Theorems.hex_95.hex_f8.Thm_Helfgott_typeII_a1_S
-- name    : Helfgott.typeII_a1_S
-- status  : Proved
-- author  : @Barry_Wu
-- created : 2026-12-15T15:22:20.92595+00:00
-- url     : https://prove2.me/theorems/95f89cfa-9296-50d8-834e-9491662923c6
-- title:
--   typeII_a1_S
-- statement:
--   clean BridgeMats2 node for second-case typeII
-- source:
--   calr3/ternary-goldbach

import Mathlib
import Definitions.hex_3e.hex_6a.Def_BridgeMats2
open MeasureTheory
open Real
open scoped BigOperators Classical
open TernaryGoldbach.MinorArcs

namespace Helfgott

theorem typeII_a1_S {α δ T : ℝ} {a : ℤ} {q : ℕ} (hT : 6e6 ≤ T)
    (h : Approx2 α (T ^ 3) δ a q (Q2 T)) (hq : T / 6 < q)
    (hq16 : 16 * (q : ℝ) ≤ T ^ 3 / U2 T) :
    ‖Helfgott.typeII (α : AddCircle (1 : ℝ)) (T ^ 3) (U2 T) (V2 T)‖ ≤
      (√(12 * a1F0 (Real.log T) * a1X0 (Real.log T) * a1B0 (Real.log T)) +
        a1SEC (Real.log T)) * (T ^ 2 * √T) := by sorry

end Helfgott
