-- Prove2me | Theorems.hex_bd.hex_01.Thm_Helfgott_typeII_a2_S
-- name    : Helfgott.typeII_a2_S
-- status  : Proved
-- author  : @Barry_Wu
-- created : 2026-12-15T15:31:13.913532+00:00
-- url     : https://prove2.me/theorems/bd014547-0de5-5018-84d8-3ef55703baa4
-- title:
--   typeII_a2_S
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

theorem typeII_a2_S {α δ T : ℝ} {a : ℤ} {q : ℕ} (hT : 6e6 ≤ T)
    (h : Approx2 α (T ^ 3) δ a q (Q2 T)) (hq16 : T ^ 3 / U2 T < 16 * (q : ℝ)) :
    ‖Helfgott.typeII (α : AddCircle (1 : ℝ)) (T ^ 3) (U2 T) (V2 T)‖ ≤
      1.413 * (Real.log T * √(Real.log T)) * (T ^ 2 * √T) := by sorry

end Helfgott
