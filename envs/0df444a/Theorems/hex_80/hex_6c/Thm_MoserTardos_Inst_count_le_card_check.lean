-- Prove2me | Theorems.hex_80.hex_6c.Thm_MoserTardos_Inst_count_le_card_check
-- name    : MoserTardos.Inst.count_le_card_check
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T04:53:03.525372+00:00
-- url     : https://prove2.me/theorems/806c193a-dae0-439a-abba-a4b4dd3deac9
-- title:
--   Inst: count le card check
-- statement:
--   The number of resamplings of `j` is at most the number of trees passing the check.
--
--   Source: https://github.com/jtraverso/moser-tardos/blob/5a3024a6d3eb442ac6925f9b3660b93c36cfb8b4/MoserTardos/Main.lean#L43-L55
-- source:
--   https://github.com/jtraverso/moser-tardos/blob/5a3024a6d3eb442ac6925f9b3660b93c36cfb8b4/MoserTardos/Main.lean#L43-L55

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
open Classical

theorem MoserTardos.Inst.count_le_card_check (a₀ : α) {t : ℕ} (T : ι × Fin t → α) (j : Fin n) :
    I.count (extend a₀ T) j t ≤
      (univ.filter fun τ : I.Tr (t + 1) j => I.Check a₀ τ T).card := by sorry
