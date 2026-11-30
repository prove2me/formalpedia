-- Prove2me | Theorems.hex_49.hex_f9.Thm_MoserTardos_Inst_dp_lt
-- name    : MoserTardos.Inst.dp_lt
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T04:39:28.85165+00:00
-- url     : https://prove2.me/theorems/49f92806-15e2-41b1-9a3b-6ded3593dafd
-- title:
--   Inst: dp lt
-- statement:
--   A step below a later step of the tree with a neighbouring event is in the tree, and strictly
--   deeper.
--
--   Source: https://github.com/jtraverso/moser-tardos/blob/5a3024a6d3eb442ac6925f9b3660b93c36cfb8b4/MoserTardos/LogTree.lean#L162-L182
-- source:
--   https://github.com/jtraverso/moser-tardos/blob/5a3024a6d3eb442ac6925f9b3660b93c36cfb8b4/MoserTardos/LogTree.lean#L162-L182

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

theorem MoserTardos.Inst.dp_lt {r u : ℕ} (hru : r < u) (hus : u ≤ s) (hadj : I.Adj (I.logAt T r) (I.logAt T u))
    (hu : I.Mem T s u) : I.Mem T s r ∧ I.dp T s u < I.dp T s r := by sorry
