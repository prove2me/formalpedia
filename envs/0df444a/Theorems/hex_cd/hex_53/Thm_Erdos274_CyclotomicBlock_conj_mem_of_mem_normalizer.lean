-- Prove2me | Theorems.hex_cd.hex_53.Thm_Erdos274_CyclotomicBlock_conj_mem_of_mem_normalizer
-- name    : Erdos274.CyclotomicBlock.conj_mem_of_mem_normalizer
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:12:05.986708+00:00
-- url     : https://prove2.me/theorems/cd5390e1-20eb-514d-ba80-07c1632eb21b
-- title:
--   Cyclotomic Block: conj mem of mem normalizer
-- statement:
--   Conjugating by an element of the normaliser keeps a subgroup's elements in it.
--
--   Source: https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/KnownCases/Solvable/CyclotomicBlock.lean#L108-L110
-- source:
--   https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/KnownCases/Solvable/CyclotomicBlock.lean#L108-L110

module
public import Definitions.hex_0a.hex_b9.Def_Erdos274_FiniteGroup_MinimalNormal
public import Mathlib.GroupTheory.PGroup
public import Mathlib.GroupTheory.Sylow
public import Mathlib.GroupTheory.Commutator.Basic
public import Mathlib.GroupTheory.GroupAction.ConjAct
public import Mathlib.GroupTheory.Solvable
public import Mathlib.Algebra.Field.ZMod
public import Definitions.hex_b0.hex_7d.Def_Erdos274_KnownCases_Solvable_CyclotomicBlock
set_option autoImplicit true
@[expose] public section
public section
open Erdos274
open Erdos274.CyclotomicBlock
open MulAction
open scoped Pointwise
universe u
variable {H : Type u} [Group H]

theorem Erdos274.CyclotomicBlock.conj_mem_of_mem_normalizer {X : Subgroup H} {x y : H}
    (hx : x ∈ Subgroup.normalizer (X : Set H)) (hy : y ∈ X) : x * y * x⁻¹ ∈ X := by sorry
