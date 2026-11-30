-- Prove2me | Theorems.hex_d0.hex_42.Thm_MoserTardos_Inst_coe_dp
-- name    : MoserTardos.Inst.coe_dp
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T04:40:02.544873+00:00
-- url     : https://prove2.me/theorems/d04216f7-1e53-5c37-befa-99e3d634a7f5
-- title:
--   Inst: coe dp
-- statement:
--   The Inst construction uses the coe dp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jtraverso/moser-tardos/blob/5a3024a6d3eb442ac6925f9b3660b93c36cfb8b4/MoserTardos/LogTree.lean#L138-L142
-- source:
--   https://github.com/jtraverso/moser-tardos/blob/5a3024a6d3eb442ac6925f9b3660b93c36cfb8b4/MoserTardos/LogTree.lean#L138-L142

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
variable {T s}

theorem MoserTardos.Inst.coe_dp {r : ℕ} (h : I.Mem T s r) : (I.dp T s r : WithBot ℕ) = I.wd T s r := by sorry
