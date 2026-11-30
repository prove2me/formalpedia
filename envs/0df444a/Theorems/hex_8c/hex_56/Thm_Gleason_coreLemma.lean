-- Prove2me | Theorems.hex_8c.hex_56.Thm_Gleason_coreLemma
-- name    : Gleason.coreLemma
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T12:32:47.720614+00:00
-- url     : https://prove2.me/theorems/8c560769-4c64-4eec-9781-5a273ace3909
-- title:
--   Gleason: core Lemma
-- statement:
--   The core lemma, in the form `Reduction.lean` consumes.
--
--   Source: https://github.com/zblore/gleason-finite-lean/blob/3a9449ce0e3e9f9355f15827ce5d99a4460efa0c/GleasonFinite/Gleason/Core.lean#L50-L50
-- source:
--   https://github.com/zblore/gleason-finite-lean/blob/3a9449ce0e3e9f9355f15827ce5d99a4460efa0c/GleasonFinite/Gleason/Core.lean#L50-L50

module
public import Definitions.hex_2b.hex_e6.Def_GleasonFinite_Gleason_Reduction
public import Definitions.hex_fe.hex_37.Def_GleasonFinite_Gleason_General
public import Definitions.hex_27.hex_c1.Def_GleasonFinite_Gleason_Core
set_option autoImplicit false
@[expose] public section
public section
open Matrix
open scoped ComplexOrder
open Gleason

theorem Gleason.coreLemma : CoreLemma := by sorry
