-- Prove2me | Theorems.hex_db.hex_53.Thm_MoserTardos_Inst_wd_of_ne
-- name    : MoserTardos.Inst.wd_of_ne
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T04:38:54.533024+00:00
-- url     : https://prove2.me/theorems/db53a0fe-832c-570a-89d8-e93d1dafd708
-- title:
--   Inst: wd of ne
-- statement:
--   The Inst construction uses the wd of ne property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jtraverso/moser-tardos/blob/5a3024a6d3eb442ac6925f9b3660b93c36cfb8b4/MoserTardos/LogTree.lean#L121-L125
-- source:
--   https://github.com/jtraverso/moser-tardos/blob/5a3024a6d3eb442ac6925f9b3660b93c36cfb8b4/MoserTardos/LogTree.lean#L121-L125

module
public import Definitions.hex_4d.hex_73.Def_MoserTardos_WitnessTree
public import Definitions.hex_c6.hex_57.Def_MoserTardos_LogTree
set_option autoImplicit true
@[expose] public section
public section
open MoserTardos
open Finset Pseudorandom
open MoserTardos.Inst
variable {ι α : Type*} [DecidableEq ι] {n : ℕ} (I : Inst ι α n)
variable (T : ι → ℕ → α) (s : ℕ)
open Classical

theorem MoserTardos.Inst.wd_of_ne {r : ℕ} (h : r ≠ s) : I.wd T s r = (Ioc r s).sup fun u =>
    (if I.Adj (I.logAt T r) (I.logAt T u) then I.wd T s u + 1 else ⊥ : WithBot ℕ) := by sorry
