-- Prove2me | Theorems.hex_86.hex_0b.Thm_DensityHalesJewett_Subspace_mapLine_eq_composeLine
-- name    : DensityHalesJewett.Subspace.mapLine_eq_composeLine
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T20:42:15.599966+00:00
-- url     : https://prove2.me/theorems/860b318d-9201-566b-b2de-54fe2fa7924e
-- title:
--   Subspace: map Line eq compose Line
-- statement:
--   The Subspace construction uses the map Line eq compose Line property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/gdahia/DensityHalesJewett/blob/1285e649d0256a848d4693377dd1244065ac49ff/DensityHalesJewett/Subspace.lean#L232-L235
-- source:
--   https://github.com/gdahia/DensityHalesJewett/blob/1285e649d0256a848d4693377dd1244065ac49ff/DensityHalesJewett/Subspace.lean#L232-L235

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

theorem DensityHalesJewett.Subspace.mapLine_eq_composeLine [Fintype (η → α)] [DecidableEq (ι → α)]
    [Nontrivial α] (V : Combinatorics.Subspace η α ι) (l : Combinatorics.Line α η) :
    mapLine V l = composeLine V l := by sorry
