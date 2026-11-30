-- Prove2me | Theorems.hex_c5.hex_0e.Thm_DensityHalesJewett_Subspace_mapLine_apply
-- name    : DensityHalesJewett.Subspace.mapLine_apply
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T20:42:15.595512+00:00
-- url     : https://prove2.me/theorems/c50e4c67-776f-5dc8-b67e-0358c451fc19
-- title:
--   Subspace: map Line apply
-- statement:
--   The Subspace construction uses the map Line apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/gdahia/DensityHalesJewett/blob/1285e649d0256a848d4693377dd1244065ac49ff/DensityHalesJewett/Subspace.lean#L238-L241
-- source:
--   https://github.com/gdahia/DensityHalesJewett/blob/1285e649d0256a848d4693377dd1244065ac49ff/DensityHalesJewett/Subspace.lean#L238-L241

module
public import Definitions.hex_ad.hex_56.Def_DensityHalesJewett_Word
public import Mathlib.Logic.Equiv.Fin.Basic
public import Definitions.hex_95.hex_21.Def_DensityHalesJewett_Subspace
set_option autoImplicit true
@[expose] public section
public section
open Finset Function
open Combinatorics
open DensityHalesJewett
open DensityHalesJewett.Subspace
variable {η α ι : Type*}

theorem DensityHalesJewett.Subspace.mapLine_apply [Fintype (η → α)] [DecidableEq (ι → α)]
    [Nontrivial α] (V : Combinatorics.Subspace η α ι) (l : Combinatorics.Line α η)
    (a : α) : mapLine V l a = V (l a) := by sorry
