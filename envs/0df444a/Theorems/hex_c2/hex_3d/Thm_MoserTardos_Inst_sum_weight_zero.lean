-- Prove2me | Theorems.hex_c2.hex_3d.Thm_MoserTardos_Inst_sum_weight_zero
-- name    : MoserTardos.Inst.sum_weight_zero
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T04:37:32.179034+00:00
-- url     : https://prove2.me/theorems/c23dbb4d-c753-41e7-a72c-a693a8d2816e
-- title:
--   Inst: sum weight zero
-- statement:
--   The Inst construction uses the sum weight zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jtraverso/moser-tardos/blob/5a3024a6d3eb442ac6925f9b3660b93c36cfb8b4/MoserTardos/GaltonWatson.lean#L56-L58
-- source:
--   https://github.com/jtraverso/moser-tardos/blob/5a3024a6d3eb442ac6925f9b3660b93c36cfb8b4/MoserTardos/GaltonWatson.lean#L56-L58

module
public import Definitions.hex_89.hex_2c.Def_MoserTardos_Defs
public import Definitions.hex_aa.hex_d4.Def_MoserTardos_GaltonWatson
set_option autoImplicit true
@[expose] public section
public section
open MoserTardos
open Finset
open MoserTardos.Inst
variable {ι α : Type*} [DecidableEq ι] {n : ℕ} (I : Inst ι α n)

theorem MoserTardos.Inst.sum_weight_zero (p : Fin n → ℝ) (j : Fin n) : ∑ τ : I.Tr 0 j, I.weight p 0 j τ = 0 := by sorry
