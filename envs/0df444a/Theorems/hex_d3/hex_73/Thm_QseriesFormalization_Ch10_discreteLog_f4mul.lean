-- Prove2me | Theorems.hex_d3.hex_73.Thm_QseriesFormalization_Ch10_discreteLog_f4mul
-- name    : QseriesFormalization.Ch10.discreteLog_f4mul
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T19:20:22.223691+00:00
-- url     : https://prove2.me/theorems/d373b6bd-e9af-5c09-99fb-0889ab774710
-- title:
--   Ch10: discrete Log f4mul
-- statement:
--   The Ch10 construction uses the discrete Log f4mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/xiangyazi24/palomar-qseries-prime-coefficients/blob/0df90a92002da988b4cbc439f5a1c76b2759a14c/QseriesFormalization/Ch10_F4.lean#L86-L91
-- source:
--   https://github.com/xiangyazi24/palomar-qseries-prime-coefficients/blob/0df90a92002da988b4cbc439f5a1c76b2759a14c/QseriesFormalization/Ch10_F4.lean#L86-L91

import Definitions.hex_17.hex_d0.Def_QseriesFormalization_Ch10_NormTheta_Defs
import Mathlib.Data.ZMod.Basic
import Definitions.hex_cc.hex_fa.Def_QseriesFormalization_Ch10_F4
set_option autoImplicit true
open QseriesFormalization
open QseriesFormalization.Ch10

theorem QseriesFormalization.Ch10.discreteLog_f4mul (p q : ZMod 2 × ZMod 2)
    (hp : p ≠ (0, 0)) (hq : q ≠ (0, 0)) :
    discreteLog (f4mul p q) = discreteLog p + discreteLog q := by sorry
