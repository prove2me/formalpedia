-- Prove2me | Theorems.hex_ca.hex_97.Thm_Helfgott_typeII_b_S_gamma
-- name    : Helfgott.typeII_b_S_gamma
-- status  : Proved
-- author  : @Barry_Wu
-- created : 2026-12-16T01:24:43.15936+00:00
-- url     : https://prove2.me/theorems/ca97dbda-985d-5e50-818e-f3492d370346
-- title:
--   typeII_b_S (true-gamma clone)
-- statement:
--   True-Euler-constant gamma-safe clone of Helfgott.typeII_b_S. The statement is unchanged modulo the gamma numerical module.
-- source:
--   Automated true-gamma clone of Helfgott.typeII_b_S

import Mathlib
import Definitions.hex_31.hex_c1.Def_BridgeMats2GammaPub
open MeasureTheory
open Real
open scoped BigOperators Classical
open TernaryGoldbach.MinorArcs

namespace Helfgott

theorem typeII_b_S_gamma {α δ T : ℝ} {a : ℤ} {q : ℕ} (hT : 6e6 ≤ T)
    (h : Approx2 α (T ^ 3) δ a q (Q2 T)) (hq : (q : ℝ) ≤ T / 6)
    (hδ8 : 8 < |δ|) (hδq : 8 * (T / 6) < |δ| * q) :
    ‖Helfgott.typeII (α : AddCircle (1 : ℝ)) (T ^ 3) (U2 T) (V2 T)‖ ≤
      (√(12 * a1F0 (Real.log T) * bX0 (Real.log T) * bB0 (Real.log T)) +
        bSEC (Real.log T)) * (T ^ 2 * √T) := by sorry

end Helfgott
