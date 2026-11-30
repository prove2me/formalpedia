-- Prove2me | Theorems.hex_88.hex_7d.Thm_Erdos274_QuotientShadow_orbit_shK
-- name    : Erdos274.QuotientShadow.orbit_shK
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T13:59:44.723375+00:00
-- url     : https://prove2.me/theorems/887de775-6d71-4810-8a9a-939e0be62326
-- title:
--   Quotient Shadow: orbit sh K
-- statement:
--   The Quotient Shadow construction uses the orbit sh K property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/KnownCases/Solvable/QuotientShadow/Basic.lean#L149-L162
-- source:
--   https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/KnownCases/Solvable/QuotientShadow/Basic.lean#L149-L162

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

theorem Erdos274.QuotientShadow.orbit_shK (j : ι) :
    orbit (shK C F j) ((C.reps j : G) : G ⧸ F) = shadow C F j := by sorry
