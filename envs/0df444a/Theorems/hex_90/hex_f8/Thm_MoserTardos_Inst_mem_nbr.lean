-- Prove2me | Theorems.hex_90.hex_f8.Thm_MoserTardos_Inst_mem_nbr
-- name    : MoserTardos.Inst.mem_nbr
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T00:23:19.323631+00:00
-- url     : https://prove2.me/theorems/90f8522e-a5d1-4adc-b7f8-2b51f2d55bf2
-- title:
--   Inst: mem nbr
-- statement:
--   The Inst construction uses the mem nbr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jtraverso/moser-tardos/blob/5a3024a6d3eb442ac6925f9b3660b93c36cfb8b4/MoserTardos/Defs.lean#L58-L61
-- source:
--   https://github.com/jtraverso/moser-tardos/blob/5a3024a6d3eb442ac6925f9b3660b93c36cfb8b4/MoserTardos/Defs.lean#L58-L61

module
public import Definitions.hex_b6.hex_61.Def_PseudorandomLib_FiniteProb
public import Definitions.hex_89.hex_2c.Def_MoserTardos_Defs
set_option autoImplicit true
@[expose] public section
public section
open MoserTardos
open Finset Pseudorandom
open MoserTardos.Inst
variable {ι α : Type*} {n : ℕ} (I : Inst ι α n)

theorem MoserTardos.Inst.mem_nbr {j k : Fin n} : k ∈ I.nbr j ↔ k ≠ j ∧ ¬ Disjoint (I.vbl j) (I.vbl k) := by sorry
