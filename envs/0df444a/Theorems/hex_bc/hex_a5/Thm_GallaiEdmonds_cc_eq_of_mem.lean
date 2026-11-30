-- Prove2me | Theorems.hex_bc.hex_a5.Thm_GallaiEdmonds_cc_eq_of_mem
-- name    : GallaiEdmonds.cc_eq_of_mem
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-26T01:57:57.268251+00:00
-- url     : https://prove2.me/theorems/bca5c82d-c361-4f60-86d1-994c83e253b1
-- title:
--   Gallai Edmonds: cc eq of mem
-- statement:
--   The Gallai Edmonds construction uses the cc eq of mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jtraverso/berge-matching/blob/f01d042c071c778fb3f432312356136a92369076/GallaiEdmondsLib/GEComponents.lean#L61-L65
-- source:
--   https://github.com/jtraverso/berge-matching/blob/f01d042c071c778fb3f432312356136a92369076/GallaiEdmondsLib/GEComponents.lean#L61-L65

module
public import Mathlib
public import Definitions.hex_ca.hex_23.Def_BergeLib_Berge
public import Definitions.hex_57.hex_e5.Def_GallaiEdmondsLib_GEComponents
set_option autoImplicit true
@[expose] public section
public section
open SimpleGraph
open GallaiEdmonds
variable {V : Type*}
variable {G : SimpleGraph V} {W W' S : Set V} {x y z : V}

theorem GallaiEdmonds.cc_eq_of_mem (h : y ∈ cc G W x) : cc G W y = cc G W x := by sorry
