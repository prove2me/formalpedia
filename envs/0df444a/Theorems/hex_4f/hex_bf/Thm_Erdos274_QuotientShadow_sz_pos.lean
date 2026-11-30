-- Prove2me | Theorems.hex_4f.hex_bf.Thm_Erdos274_QuotientShadow_sz_pos
-- name    : Erdos274.QuotientShadow.sz_pos
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:10:11.416357+00:00
-- url     : https://prove2.me/theorems/4fbf3e04-c04d-4caf-8b17-328f8febe94e
-- title:
--   Quotient Shadow: sz pos
-- statement:
--   The Quotient Shadow construction uses the sz pos property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/KnownCases/Solvable/QuotientShadow/Basic.lean#L43-L47
-- source:
--   https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/KnownCases/Solvable/QuotientShadow/Basic.lean#L43-L47

module
public import Definitions.hex_dc.hex_90.Def_Erdos274_ExactCovering_Pieces
public import Definitions.hex_dc.hex_b0.Def_Erdos274_KnownCases_Solvable_OrbitUnionBound
public import Mathlib.GroupTheory.QuotientGroup.Basic
public import Mathlib.GroupTheory.Index
public import Definitions.hex_b6.hex_17.Def_Erdos274_KnownCases_Solvable_QuotientShadow_Basic
set_option autoImplicit true
@[expose] public section
public section
open Erdos274
open MulAction Finset
open scoped Pointwise
universe u v
open Erdos274.QuotientShadow
variable {G : Type u} [Group G] {ι : Type v} [Fintype ι]
open NormaliserSlice MassForm
variable [Fintype G] (C : Group.ExactCovering G ι) (F : Subgroup G)

theorem Erdos274.QuotientShadow.sz_pos (j : ι) : 0 < sz C F j := by sorry
