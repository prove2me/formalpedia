-- Prove2me | Theorems.hex_c1.hex_3a.Thm_MatchingPolytope_valid_edgeSet
-- name    : MatchingPolytope.valid_edgeSet
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-26T23:27:35.498052+00:00
-- url     : https://prove2.me/theorems/c13a2f61-8d19-54a7-98c3-2273d13651fe
-- title:
--   Matching Polytope: valid edge Set
-- statement:
--   The Matching Polytope construction uses the valid edge Set property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jtraverso/edmonds-matching-polytope/blob/6198b8314ac88a5638120fcf15d5b58c024caaab/MatchingPolytope/PerfectMatchingPolytope.lean#L89-L90
-- source:
--   https://github.com/jtraverso/edmonds-matching-polytope/blob/6198b8314ac88a5638120fcf15d5b58c024caaab/MatchingPolytope/PerfectMatchingPolytope.lean#L89-L90

module
public import Definitions.hex_02.hex_3d.Def_MatchingPolytope_Defs
public import Definitions.hex_2e.hex_f2.Def_MatchingPolytope_Induction
public import Definitions.hex_dc.hex_d0.Def_MatchingPolytope_PerfectMatchingPolytope
set_option autoImplicit true
@[expose] public section
public section
open MatchingPolytope
open Finset Multi
variable {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

theorem MatchingPolytope.valid_edgeSet : Valid (edgeEnds G) univ univ := by sorry
