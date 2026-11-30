-- Prove2me | Theorems.hex_98.hex_33.Thm_Light_pow_lt_of_lt_cbrtLeast
-- name    : Light.pow_lt_of_lt_cbrtLeast
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-03T07:38:16.27045+00:00
-- url     : https://prove2.me/theorems/983383b5-0b03-4dc8-99dd-d0c4b08e4ba4
-- title:
--   Light: pow lt of lt cbrt Least
-- statement:
--   The Light construction uses the pow lt of lt cbrt Least property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Wang-jiong-han/3sum-weighted-cache/blob/ac885d10bdbf723c3e0549198f9345bedf2a4131/Submission/ThreeSumApsp/Lang/Lib/Logs.lean#L149-L150
-- source:
--   https://github.com/Wang-jiong-han/3sum-weighted-cache/blob/ac885d10bdbf723c3e0549198f9345bedf2a4131/Submission/ThreeSumApsp/Lang/Lib/Logs.lean#L149-L150

module
public import Definitions.hex_97.hex_c7.Def_Submission_ThreeSumApsp_Lang_Tactics
public import Mathlib.Data.Nat.Log
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Definitions.hex_18.hex_74.Def_Submission_ThreeSumApsp_Lang_Lib_Logs
set_option autoImplicit false
public section
open Light
variable {lim : Limits} {P : Program} {d : ℕ}
open Logs

theorem Light.pow_lt_of_lt_cbrtLeast {n s : ℕ} (h : s < cbrtLeast n) : s ^ 3 < n := by sorry
