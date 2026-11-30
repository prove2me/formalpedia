-- Prove2me | Theorems.hex_49.hex_04.Thm_MoserTardos_Inst_not_ev_of_firstViolated_eq_none
-- name    : MoserTardos.Inst.not_ev_of_firstViolated_eq_none
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T05:03:22.392185+00:00
-- url     : https://prove2.me/theorems/49041c4c-f85f-4725-9e65-a9abd5e24d79
-- title:
--   Inst: not ev of first Violated eq none
-- statement:
--   The Inst construction uses the not ev of first Violated eq none property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jtraverso/moser-tardos/blob/5a3024a6d3eb442ac6925f9b3660b93c36cfb8b4/MoserTardos/Main.lean#L149-L155
-- source:
--   https://github.com/jtraverso/moser-tardos/blob/5a3024a6d3eb442ac6925f9b3660b93c36cfb8b4/MoserTardos/Main.lean#L149-L155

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

theorem MoserTardos.Inst.not_ev_of_firstViolated_eq_none {ω : ι → α} (h : I.firstViolated ω = none) (j : Fin n) :
    ¬ I.ev j ω := by sorry
