-- Prove2me | Theorems.hex_53.hex_8b.Thm_MoserTardos_Inst_mem_descF
-- name    : MoserTardos.Inst.mem_descF
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T04:40:49.589286+00:00
-- url     : https://prove2.me/theorems/538b5086-7ade-49a9-8672-97b4c934dd07
-- title:
--   Inst: mem desc F
-- statement:
--   The Inst construction uses the mem desc F property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jtraverso/moser-tardos/blob/5a3024a6d3eb442ac6925f9b3660b93c36cfb8b4/MoserTardos/LogTree.lean#L305-L309
-- source:
--   https://github.com/jtraverso/moser-tardos/blob/5a3024a6d3eb442ac6925f9b3660b93c36cfb8b4/MoserTardos/LogTree.lean#L305-L309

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
variable {j₀ : Fin n}

theorem MoserTardos.Inst.mem_descF {u r : ℕ} : u ∈ I.descF T s r ↔ I.IsDesc T s u r := by sorry
