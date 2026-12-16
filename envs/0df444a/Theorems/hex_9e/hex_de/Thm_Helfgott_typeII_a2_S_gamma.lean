-- Prove2me | Theorems.hex_9e.hex_de.Thm_Helfgott_typeII_a2_S_gamma
-- name    : Helfgott.typeII_a2_S_gamma
-- status  : Proved
-- author  : @Barry_Wu
-- created : 2026-12-16T01:24:23.641273+00:00
-- url     : https://prove2.me/theorems/9ede7793-cf9b-5580-a387-bcbd1f276a7f
-- title:
--   typeII_a2_S (true-gamma clone)
-- statement:
--   True-Euler-constant gamma-safe clone of Helfgott.typeII_a2_S. The statement is unchanged modulo the gamma numerical module.
-- source:
--   Automated true-gamma clone of Helfgott.typeII_a2_S

import Mathlib
import Definitions.hex_31.hex_c1.Def_BridgeMats2GammaPub
open MeasureTheory
open Real
open scoped BigOperators Classical
open TernaryGoldbach.MinorArcs

namespace Helfgott

theorem typeII_a2_S_gamma {α δ T : ℝ} {a : ℤ} {q : ℕ} (hT : 6e6 ≤ T)
    (h : Approx2 α (T ^ 3) δ a q (Q2 T)) (hq16 : T ^ 3 / U2 T < 16 * (q : ℝ)) :
    ‖Helfgott.typeII (α : AddCircle (1 : ℝ)) (T ^ 3) (U2 T) (V2 T)‖ ≤
      1.413 * (Real.log T * √(Real.log T)) * (T ^ 2 * √T) := by sorry

end Helfgott
