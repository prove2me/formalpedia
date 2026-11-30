-- Prove2me | Theorems.hex_65.hex_30.Thm_MoserTardos_Inst_exists_par
-- name    : MoserTardos.Inst.exists_par
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T04:41:45.833875+00:00
-- url     : https://prove2.me/theorems/6530e758-bda0-49de-a7e9-486e75fe3147
-- title:
--   Inst: exists par
-- statement:
--   The Inst construction uses the exists par property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jtraverso/moser-tardos/blob/5a3024a6d3eb442ac6925f9b3660b93c36cfb8b4/MoserTardos/LogTree.lean#L266-L271
-- source:
--   https://github.com/jtraverso/moser-tardos/blob/5a3024a6d3eb442ac6925f9b3660b93c36cfb8b4/MoserTardos/LogTree.lean#L266-L271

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

theorem MoserTardos.Inst.exists_par {r : ℕ} (hr : I.Mem T s r) (hrs : r ≠ s) : ∃ u, I.par T s r = some u := by sorry
