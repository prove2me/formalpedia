-- Prove2me | Theorems.hex_c2.hex_46.Thm_MoserTardos_Inst_logAt_succ_eq_none
-- name    : MoserTardos.Inst.logAt_succ_eq_none
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T05:55:01.938806+00:00
-- url     : https://prove2.me/theorems/c246ac48-dc36-47bd-96be-f9b20d70a950
-- title:
--   Inst: log At succ eq none
-- statement:
--   The Inst construction uses the log At succ eq none property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jtraverso/moser-tardos/blob/5a3024a6d3eb442ac6925f9b3660b93c36cfb8b4/MoserTardos/Main.lean#L110-L118
-- source:
--   https://github.com/jtraverso/moser-tardos/blob/5a3024a6d3eb442ac6925f9b3660b93c36cfb8b4/MoserTardos/Main.lean#L110-L118

module
public import Definitions.hex_c6.hex_57.Def_MoserTardos_LogTree
public import Definitions.hex_62.hex_12.Def_MoserTardos_Main
set_option autoImplicit true
@[expose] public section
public section
open MoserTardos
open Finset Pseudorandom
open MoserTardos.Inst
variable {ι α : Type*} [DecidableEq ι] {n : ℕ} (I : Inst ι α n)
variable [Fintype ι] [Fintype α] {P : ι → α → ℝ} {x : Fin n → ℝ}

theorem MoserTardos.Inst.logAt_succ_eq_none {T : ι → ℕ → α} {r : ℕ} (h : I.logAt T r = none) :
    I.logAt T (r + 1) = none := by sorry
