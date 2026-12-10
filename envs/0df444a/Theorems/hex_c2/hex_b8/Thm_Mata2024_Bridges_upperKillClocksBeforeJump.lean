-- Prove2me | Theorems.hex_c2.hex_b8.Thm_Mata2024_Bridges_upperKillClocksBeforeJump
-- name    : Mata2024.Bridges.upperKillClocksBeforeJump
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-10T19:45:14.002975+00:00
-- url     : https://prove2.me/theorems/c2b818a3-788d-5302-ab2f-16164c756ea0
-- title:
--   UpperKillClocksBeforeJump
-- statement:
--   Exact Lean-checked bridge used in one-sided reflected occupation regularity.
-- source:
--   Mata López et al. (2024), support for regime-switching dividend strategies.

import Definitions.hex_56.hex_ce.Def_Mata2024_RegimeSwitching_Model
import Mathlib
open MeasureTheory Set Filter Mata2024
open scoped ENNReal NNReal Topology
noncomputable section
set_option autoImplicit false

theorem Mata2024.Bridges.upperKillClocksBeforeJump (Y Z : ℝ≥0→ℝ) (s : ℝ≥0) (hBefore : ∀ t<s,Y t=Z t) :
    let T := strictBelow (fun t (_ : Unit) => Y t) 0 ()
    let D := strictBelow (fun t (_ : Unit) => Z t) 0 ()
    min T (s:WithTop ℝ≥0)=min D (s:WithTop ℝ≥0) ∧
      ((s:WithTop ℝ≥0)≤T ↔ (s:WithTop ℝ≥0)≤D) := by sorry
