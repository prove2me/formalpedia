-- Prove2me | Theorems.hex_d6.hex_11.Thm_Helfgott_typeII_b_S
-- name    : Helfgott.typeII_b_S
-- status  : Proved
-- author  : @Barry_Wu
-- created : 2026-12-15T15:38:49.527354+00:00
-- url     : https://prove2.me/theorems/d61105e9-cadd-533a-ac0d-bdc29fe22339
-- title:
--   typeII_b_S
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

theorem typeII_b_S {α δ T : ℝ} {a : ℤ} {q : ℕ} (hT : 6e6 ≤ T)
    (h : Approx2 α (T ^ 3) δ a q (Q2 T)) (hq : (q : ℝ) ≤ T / 6)
    (hδ8 : 8 < |δ|) (hδq : 8 * (T / 6) < |δ| * q) :
    ‖Helfgott.typeII (α : AddCircle (1 : ℝ)) (T ^ 3) (U2 T) (V2 T)‖ ≤
      (√(12 * a1F0 (Real.log T) * bX0 (Real.log T) * bB0 (Real.log T)) +
        bSEC (Real.log T)) * (T ^ 2 * √T) := by sorry

end Helfgott
