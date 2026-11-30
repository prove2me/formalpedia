-- Prove2me | Theorems.hex_96.hex_f1.Thm_ULHC_T_bwdT_time
-- name    : ULHC.T.bwdT_time
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-24T04:16:23.966871+00:00
-- url     : https://prove2.me/theorems/96f18980-27ac-4d89-b0ed-c0411f7dc7a7
-- title:
--   T: bwd T time
-- statement:
--   The T construction uses the bwd T time property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/zzyzek/SolidGridGraphHamiltonianCycle2D-Lean/blob/ff168b1a209d760cb25b5b85c7f7059ee34bff97/ULHC/Timed/TwoFactor.lean#L233-L235
-- source:
--   https://github.com/zzyzek/SolidGridGraphHamiltonianCycle2D-Lean/blob/ff168b1a209d760cb25b5b85c7f7059ee34bff97/ULHC/Timed/TwoFactor.lean#L233-L235

import Definitions.hex_d9.hex_77.Def_ULHC_Timed_Conn
import Definitions.hex_46.hex_af.Def_ULHC_CostTwoFactor
import Definitions.hex_17.hex_8a.Def_ULHC_Timed_TwoFactor
set_option autoImplicit true
open ULHC ULHC.T
open Finset TF

theorem ULHC.T.bwdT_time (V : Finset Pt) (F : Finset Edge) (L : Finset Pt) (v : Pt) (e : Edge) :
    (bwdT V F L v e).time = 8 := by sorry
