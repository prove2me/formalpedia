-- Prove2me | Theorems.hex_75.hex_b4.Thm_Helfgott_typeII_a1_S_gamma
-- name    : Helfgott.typeII_a1_S_gamma
-- status  : Proved
-- author  : @Barry_Wu
-- created : 2026-12-16T01:23:58.987642+00:00
-- url     : https://prove2.me/theorems/75b44819-355f-507f-bfe8-da7449abdb63
-- title:
--   typeII_a1_S (true-gamma clone)
-- statement:
--   True-Euler-constant gamma-safe clone of Helfgott.typeII_a1_S. The statement is unchanged modulo the gamma numerical module.
-- source:
--   Automated true-gamma clone of Helfgott.typeII_a1_S

import Mathlib
import Definitions.hex_31.hex_c1.Def_BridgeMats2GammaPub
open MeasureTheory
open Real
open scoped BigOperators Classical
open TernaryGoldbach.MinorArcs

namespace Helfgott

theorem typeII_a1_S_gamma {α δ T : ℝ} {a : ℤ} {q : ℕ} (hT : 6e6 ≤ T)
    (h : Approx2 α (T ^ 3) δ a q (Q2 T)) (hq : T / 6 < q)
    (hq16 : 16 * (q : ℝ) ≤ T ^ 3 / U2 T) :
    ‖Helfgott.typeII (α : AddCircle (1 : ℝ)) (T ^ 3) (U2 T) (V2 T)‖ ≤
      (√(12 * a1F0 (Real.log T) * a1X0 (Real.log T) * a1B0 (Real.log T)) +
        a1SEC (Real.log T)) * (T ^ 2 * √T) := by sorry

end Helfgott
