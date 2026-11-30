-- Prove2me | Theorems.hex_be.hex_67.Thm_DensityHalesJewett_GrahamRothschild_ofBlocks_idxFun_of_notMem
-- name    : DensityHalesJewett.GrahamRothschild.ofBlocks_idxFun_of_notMem
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T20:43:44.61477+00:00
-- url     : https://prove2.me/theorems/be67a8c6-9d7e-4fb1-b1b9-fe12e21834fc
-- title:
--   Graham Rothschild: of Blocks idx Fun of not Mem
-- statement:
--   The Graham Rothschild construction uses the of Blocks idx Fun of not Mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/gdahia/DensityHalesJewett/blob/1285e649d0256a848d4693377dd1244065ac49ff/DensityHalesJewett/GrahamRothschild.lean#L72-L75
-- source:
--   https://github.com/gdahia/DensityHalesJewett/blob/1285e649d0256a848d4693377dd1244065ac49ff/DensityHalesJewett/GrahamRothschild.lean#L72-L75

module
public import Definitions.hex_66.hex_ac.Def_DensityHalesJewett_Canonization
public import Definitions.hex_fc.hex_23.Def_DensityHalesJewett_FiniteUnions
public import Definitions.hex_95.hex_21.Def_DensityHalesJewett_Subspace
public import Mathlib.Order.Lattice.Nat
public import Mathlib.Combinatorics.Pigeonhole
public import Mathlib.Data.Finset.Sort
public import Mathlib.Logic.Equiv.Fin.Basic
public import Definitions.hex_3f.hex_1a.Def_DensityHalesJewett_GrahamRothschild
set_option autoImplicit true
@[expose] public section
public section
open Finset
open Combinatorics
open DensityHalesJewett
open DensityHalesJewett.GrahamRothschild
open Subspace
variable {α ι C : Type*} [DecidableEq ι] {m n : ℕ}
variable {a₀ : α} {E : Fin m → Finset ι} {hE : ∀ j, (E j).Nonempty}
  {hEE : ∀ i j, i ≠ j → Disjoint (E i) (E j)}

theorem DensityHalesJewett.GrahamRothschild.ofBlocks_idxFun_of_notMem {i : ι} (hi : ∀ j, i ∉ E j) :
    (ofBlocks a₀ E hE hEE).idxFun i = Sum.inl a₀ := by sorry
