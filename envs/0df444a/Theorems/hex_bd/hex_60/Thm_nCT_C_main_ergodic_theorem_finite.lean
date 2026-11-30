-- Prove2me | Theorems.hex_bd.hex_60.Thm_nCT_C_main_ergodic_theorem_finite
-- name    : nCT.C_main_ergodic_theorem_finite
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T02:24:31.807359+00:00
-- url     : https://prove2.me/theorems/bd60137a-68e5-40ab-8086-b03669bdf6d1
-- title:
--   n CT: C main ergodic theorem finite
-- statement:
--   The constant appearing in the main ergodic theorem is finite.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Theorems.lean#L46-L47
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Theorems.lean#L46-L47

module
public import Definitions.hex_0a.hex_fb.Def_LeanNct_Defs
public import Definitions.hex_a2.hex_9a.Def_LeanNct_Auto_RealToErgodic
public import Definitions.hex_cc.hex_4e.Def_LeanNct_Auto_Tao
public import Definitions.hex_3a.hex_f0.Def_LeanNct_Theorems
set_option autoImplicit true
@[expose] public section
open nCT
public section
noncomputable section
open MeasureTheory Set ENNReal Filter
open scoped SchwartzMap Topology
variable {n : ℕ}
variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

theorem nCT.C_main_ergodic_theorem_finite (n : ℕ) (r : ℝ) : C_main_ergodic_theorem n r < ∞ := by sorry
