-- Prove2me | Theorems.hex_5b.hex_7b.Thm_MoserTardos_Inst_nres_eq_idx
-- name    : MoserTardos.Inst.nres_eq_idx
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T04:46:49.823581+00:00
-- url     : https://prove2.me/theorems/5b7bf353-5fbc-41fb-a720-85fa10749977
-- title:
--   Inst: nres eq idx
-- statement:
--   When step `u` of the tree is checked, a variable `i` of its event has been resampled once for
--   each step of the tree deeper than `u` whose event involves `i`.
--
--   Source: https://github.com/jtraverso/moser-tardos/blob/5a3024a6d3eb442ac6925f9b3660b93c36cfb8b4/MoserTardos/LogTree.lean#L463-L498
-- source:
--   https://github.com/jtraverso/moser-tardos/blob/5a3024a6d3eb442ac6925f9b3660b93c36cfb8b4/MoserTardos/LogTree.lean#L463-L498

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

theorem MoserTardos.Inst.nres_eq_idx (hs : I.logAt T s = some j₀) {u : ℕ} (hu : I.Mem T s u) {i : ι}
    (hi : i ∈ I.vbl (I.lab T j₀ u)) {d : ℕ} (hsd : s ≤ d) :
    I.nres T i u = I.idx (I.verts (d + 1) j₀ (I.build T s d s j₀) 0).toFinset
      (I.lab T j₀ u, I.dp T s u) i := by sorry
