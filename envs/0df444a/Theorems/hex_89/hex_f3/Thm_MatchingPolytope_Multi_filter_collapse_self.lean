-- Prove2me | Theorems.hex_89.hex_f3.Thm_MatchingPolytope_Multi_filter_collapse_self
-- name    : MatchingPolytope.Multi.filter_collapse_self
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-26T23:21:54.254051+00:00
-- url     : https://prove2.me/theorems/89f3bdf5-914d-4d8e-a558-a5523ebe8a81
-- title:
--   Multi: filter collapse self
-- statement:
--   The Multi construction uses the filter collapse self property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jtraverso/edmonds-matching-polytope/blob/6198b8314ac88a5638120fcf15d5b58c024caaab/MatchingPolytope/Shrink.lean#L129-L140
-- source:
--   https://github.com/jtraverso/edmonds-matching-polytope/blob/6198b8314ac88a5638120fcf15d5b58c024caaab/MatchingPolytope/Shrink.lean#L129-L140

module
public import Definitions.hex_fc.hex_20.Def_MatchingPolytope_Multigraph
public import Definitions.hex_a0.hex_09.Def_MatchingPolytope_Shrink
set_option autoImplicit true
@[expose] public section
public section
open MatchingPolytope MatchingPolytope.Multi
open Finset
variable {V E : Type*}
variable [DecidableEq V]
variable {ends : E → Sym2 V} {W : Finset V} {F : Finset E}

theorem MatchingPolytope.Multi.filter_collapse_self {R : Finset V} {r : V} (hr : r ∈ R) (hRW : R ⊆ W) :
    W.filter (fun u => collapse R r u ∈ ({r} : Finset V)) = R := by sorry
