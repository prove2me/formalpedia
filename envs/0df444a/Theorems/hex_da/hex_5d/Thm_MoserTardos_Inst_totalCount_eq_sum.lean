-- Prove2me | Theorems.hex_da.hex_5d.Thm_MoserTardos_Inst_totalCount_eq_sum
-- name    : MoserTardos.Inst.totalCount_eq_sum
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T04:59:23.058219+00:00
-- url     : https://prove2.me/theorems/da5d484a-b948-4117-a7a0-556c33d28175
-- title:
--   Inst: total Count eq sum
-- statement:
--   The Inst construction uses the total Count eq sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jtraverso/moser-tardos/blob/5a3024a6d3eb442ac6925f9b3660b93c36cfb8b4/MoserTardos/Main.lean#L82-L97
-- source:
--   https://github.com/jtraverso/moser-tardos/blob/5a3024a6d3eb442ac6925f9b3660b93c36cfb8b4/MoserTardos/Main.lean#L82-L97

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

theorem MoserTardos.Inst.totalCount_eq_sum (T : ι → ℕ → α) (t : ℕ) :
    I.totalCount T t = ∑ j, I.count T j t := by sorry
