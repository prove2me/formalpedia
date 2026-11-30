-- Prove2me | Theorems.hex_83.hex_fe.Thm_ULHC_isChain_append
-- name    : ULHC.isChain_append
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-24T02:54:45.148808+00:00
-- url     : https://prove2.me/theorems/83feadee-00a1-4f8a-b853-46efe4d411be
-- title:
--   ULHC: is Chain append
-- statement:
--   The ULHC construction uses the is Chain append property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/zzyzek/SolidGridGraphHamiltonianCycle2D-Lean/blob/ff168b1a209d760cb25b5b85c7f7059ee34bff97/ULHC/Chain.lean#L541-L549
-- source:
--   https://github.com/zzyzek/SolidGridGraphHamiltonianCycle2D-Lean/blob/ff168b1a209d760cb25b5b85c7f7059ee34bff97/ULHC/Chain.lean#L541-L549

import Definitions.hex_5e.hex_0f.Def_ULHC_V2
import Definitions.hex_da.hex_e4.Def_ULHC_Chain
import Theorems.hex_aa.hex_ee.Thm_ULHC_Edge_hi_mk
import Theorems.hex_d4.hex_06.Thm_ULHC_Edge_lo_h
import Theorems.hex_b4.hex_dc.Thm_ULHC_Edge_lo_v
import Theorems.hex_38.hex_10.Thm_ULHC_Edge_q_h
import Theorems.hex_e2.hex_d0.Thm_ULHC_Edge_q_v
attribute [local simp] ULHC.Edge.hi_mk
attribute [local simp] ULHC.Edge.lo_h
attribute [local simp] ULHC.Edge.lo_v
attribute [local simp] ULHC.Edge.q_h
attribute [local simp] ULHC.Edge.q_v


set_option autoImplicit true
open ULHC
open Finset Classical

theorem ULHC.isChain_append {R : Pt → Pt → Prop} {u : Pt} {l : List Pt} {d : Pt}
    (h : List.IsChain R (u :: l)) (hd : R ((u :: l).getLast (by simp)) d) :
    List.IsChain R (u :: (l ++ [d])) := by sorry
