-- Prove2me | Theorems.hex_bc.hex_8c.Thm_Erdos274_QuotientShadow_sz_dvd_index
-- name    : Erdos274.QuotientShadow.sz_dvd_index
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T13:49:01.138991+00:00
-- url     : https://prove2.me/theorems/bc8cb034-5ab2-56ec-b146-99963a364e7b
-- title:
--   Quotient Shadow: sz dvd index
-- statement:
--   The Quotient Shadow construction uses the sz dvd index property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/KnownCases/Solvable/QuotientShadow/Basic.lean#L164-L166
-- source:
--   https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/KnownCases/Solvable/QuotientShadow/Basic.lean#L164-L166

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
variable [Fintype G] (C : Group.ExactCovering G ι) (F : Subgroup G)
variable [F.Normal]

theorem Erdos274.QuotientShadow.sz_dvd_index (j : ι) : sz C F j ∣ F.index := by sorry
