-- Prove2me | Theorems.hex_d5.hex_34.Thm_ThreeSumApsp_WordRam_exec_mono
-- name    : ThreeSumApsp.WordRam.exec_mono
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-03T08:09:40.938333+00:00
-- url     : https://prove2.me/theorems/d5341c1a-7d18-43d9-925d-717ed4214450
-- title:
--   Word Ram: exec mono
-- statement:
--   More time does not change the outcome of a run.
--
--   Source: https://github.com/Wang-jiong-han/3sum-weighted-cache/blob/ac885d10bdbf723c3e0549198f9345bedf2a4131/Submission/ThreeSumApsp/Machine/Steps.lean#L174-L184
-- source:
--   https://github.com/Wang-jiong-han/3sum-weighted-cache/blob/ac885d10bdbf723c3e0549198f9345bedf2a4131/Submission/ThreeSumApsp/Machine/Steps.lean#L174-L184

import Definitions.hex_df.hex_b3.Def_Submission_EndStatement
import Definitions.hex_f8.hex_c5.Def_Submission_ThreeSumApsp_Util_Basic
import Mathlib.Data.Set.Function
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Definitions.hex_ae.hex_87.Def_Submission_ThreeSumApsp_Machine_Steps
set_option autoImplicit false
section
open ThreeSumApsp ThreeSumApsp.WordRam
open EndStatement (Instr exec loadWords)
variable {W : ℕ} {P : List Instr}

theorem ThreeSumApsp.WordRam.exec_mono {t t' : ℕ} {c : Cfg W} {r : Bool × (ℤ → BitVec W)}
    (h : exec P t c.pc c.mem = some r) (ht : t ≤ t') : exec P t' c.pc c.mem = some r := by sorry
