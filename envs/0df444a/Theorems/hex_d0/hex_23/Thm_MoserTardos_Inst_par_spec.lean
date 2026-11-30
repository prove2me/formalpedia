-- Prove2me | Theorems.hex_d0.hex_23.Thm_MoserTardos_Inst_par_spec
-- name    : MoserTardos.Inst.par_spec
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T04:38:56.855023+00:00
-- url     : https://prove2.me/theorems/d023ddec-d541-4c9f-b9ac-a791c16db227
-- title:
--   Inst: par spec
-- statement:
--   The Inst construction uses the par spec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jtraverso/moser-tardos/blob/5a3024a6d3eb442ac6925f9b3660b93c36cfb8b4/MoserTardos/LogTree.lean#L257-L264
-- source:
--   https://github.com/jtraverso/moser-tardos/blob/5a3024a6d3eb442ac6925f9b3660b93c36cfb8b4/MoserTardos/LogTree.lean#L257-L264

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

theorem MoserTardos.Inst.par_spec {r u : ℕ} (h : I.par T s r = some u) :
    r < u ∧ u ≤ s ∧ I.Adj (I.logAt T r) (I.logAt T u) ∧ I.Mem T s u ∧ I.Mem T s r ∧
      I.dp T s r = I.dp T s u + 1 := by sorry
