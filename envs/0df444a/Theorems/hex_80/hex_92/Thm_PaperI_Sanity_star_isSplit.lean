-- Prove2me | Theorems.hex_80.hex_92.Thm_PaperI_Sanity_star_isSplit
-- name    : PaperI.Sanity.star_isSplit
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T03:08:45.720116+00:00
-- url     : https://prove2.me/theorems/8092e94d-7b03-4948-9617-a7c921edd59a
-- title:
--   Sanity: star is Split
-- statement:
--   The Sanity construction uses the star is Split property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jtraverso/erdos81-fractional-split-profiles/blob/f8690bcba57bddc5deefd8626f5b07e0d63e6086/ErdosPaperI/SimpleGraphBridgeSanity.lean#L122-L132
-- source:
--   https://github.com/jtraverso/erdos81-fractional-split-profiles/blob/f8690bcba57bddc5deefd8626f5b07e0d63e6086/ErdosPaperI/SimpleGraphBridgeSanity.lean#L122-L132

module
public import Mathlib
public import Definitions.hex_ec.hex_21.Def_ErdosPaperI_SimpleGraphBridge
public import Definitions.hex_ba.hex_f5.Def_ErdosPaperI_SimpleGraphBridgeSanity
set_option autoImplicit true
@[expose] public section
public section
open PaperI PaperI.Sanity
open Finset

theorem PaperI.Sanity.star_isSplit : IsSplit star := by sorry
