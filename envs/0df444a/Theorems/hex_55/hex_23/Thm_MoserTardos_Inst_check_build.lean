-- Prove2me | Theorems.hex_55.hex_23.Thm_MoserTardos_Inst_check_build
-- name    : MoserTardos.Inst.check_build
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T04:46:40.617812+00:00
-- url     : https://prove2.me/theorems/5523f3b1-03cb-59eb-a67b-7fef9064aa5d
-- title:
--   Inst: check build
-- statement:
--   **The coupling.** The witness tree of a step resampling `j₀` passes the `τ`-check on the
--   table that drives the run.
--
--   Source: https://github.com/jtraverso/moser-tardos/blob/5a3024a6d3eb442ac6925f9b3660b93c36cfb8b4/MoserTardos/LogTree.lean#L502-L533
-- source:
--   https://github.com/jtraverso/moser-tardos/blob/5a3024a6d3eb442ac6925f9b3660b93c36cfb8b4/MoserTardos/LogTree.lean#L502-L533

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

theorem MoserTardos.Inst.check_build (a₀ : α) {L d : ℕ} (T' : ι × Fin L → α)
    (hs : I.logAt (extend a₀ T') s = some j₀) (hsL : s < L) (hsd : s ≤ d) :
    I.Check a₀ (I.build (extend a₀ T') s d s j₀) T' := by sorry
