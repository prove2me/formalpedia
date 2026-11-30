-- Prove2me | Theorems.hex_9f.hex_e2.Thm_Scott1982_InfoSys_LamEnt_of_mem
-- name    : Scott1982.InfoSys.LamEnt_of_mem
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T04:16:41.234173+00:00
-- url     : https://prove2.me/theorems/9fe20d6a-1e20-556b-a19e-c757fa09a75c
-- title:
--   Info Sys: Lam Ent of mem
-- statement:
--   The Info Sys construction uses the Lam Ent of mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/catskillsresearch/scott1982/blob/d3221eec09505aa75e1b818aabc73f1f04339bdc/Scott1982/Factoid82.lean#L854-L857
-- source:
--   https://github.com/catskillsresearch/scott1982/blob/d3221eec09505aa75e1b818aabc73f1f04339bdc/Scott1982/Factoid82.lean#L854-L857

import Definitions.hex_a0.hex_4f.Def_Scott1982_FunctionSpace
import Definitions.hex_01.hex_00.Def_Scott1982_Sum
import Mathlib.Data.Finset.Card
import Definitions.hex_58.hex_89.Def_Scott1982_Factoid82
set_option autoImplicit true
open Scott1982
open Scott1982.Constructive
open Scott1982.InfoSys
set_option linter.unusedSectionVars false
variable {α : Type*} [DecidableEq α]
variable (A : InfoSys α)

theorem Scott1982.InfoSys.LamEnt_of_mem {u : Finset (RawLamToken α)} {t : RawLamToken α}
    (hu : LamCon A u) (ht : t ∈ u) : LamEnt A u t := by sorry
