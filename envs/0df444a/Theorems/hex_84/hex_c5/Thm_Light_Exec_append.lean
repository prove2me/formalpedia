-- Prove2me | Theorems.hex_84.hex_c5.Thm_Light_Exec_append
-- name    : Light.Exec.append
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-03T07:19:35.331324+00:00
-- url     : https://prove2.me/theorems/84c5d2f9-8bd7-4c56-bc72-916ccfad6452
-- title:
--   Exec: append
-- statement:
--   A run stays a run when procedures are appended to the program.
--
--   Source: https://github.com/Wang-jiong-han/3sum-weighted-cache/blob/ac885d10bdbf723c3e0549198f9345bedf2a4131/Submission/ThreeSumApsp/Lang/Logic.lean#L62-L73
-- source:
--   https://github.com/Wang-jiong-han/3sum-weighted-cache/blob/ac885d10bdbf723c3e0549198f9345bedf2a4131/Submission/ThreeSumApsp/Lang/Logic.lean#L62-L73

module
public import Definitions.hex_4d.hex_f8.Def_Submission_ThreeSumApsp_Lang_Syntax
public import Definitions.hex_f8.hex_c5.Def_Submission_ThreeSumApsp_Util_Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Order.ConditionallyCompleteLattice.Basic
public import Mathlib.Tactic.Ring
public import Definitions.hex_d2.hex_9b.Def_Submission_ThreeSumApsp_Lang_Logic
set_option autoImplicit false
public section
open Light
variable {lim : Limits} {P : Program} {d : ℕ}

theorem Light.Exec.append {s : Stmt} {σ σ' : State} {c : ℕ} (h : Exec lim P d s σ σ' c) (R : Program) :
    Exec lim (P ++ R) d s σ σ' c := by sorry
