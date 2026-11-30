-- Prove2me | Theorems.hex_4c.hex_fe.Thm_C6BipartiteDomination_paper11K4_right_degree_eq_incident_card
-- name    : C6BipartiteDomination.paper11K4_right_degree_eq_incident_card
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-26T21:57:54.849417+00:00
-- url     : https://prove2.me/theorems/4cfeb021-1f52-5ff1-a6ba-df664eb1ef3c
-- title:
--   C6 Bipartite Domination: paper11 K4 right degree eq incident card
-- statement:
--   The C6 Bipartite Domination construction uses the paper11 K4 right degree eq incident card property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/shouanrenhechun/Myproofone/blob/1ea9e19dd469cb34f9a5ab28e2bed848682905bd/C6BipartiteDomination/PaperSection11_2.lean#L112-L142
-- source:
--   https://github.com/shouanrenhechun/Myproofone/blob/1ea9e19dd469cb34f9a5ab28e2bed848682905bd/C6BipartiteDomination/PaperSection11_2.lean#L112-L142

import Definitions.hex_53.hex_d8.Def_C6BipartiteDomination_PaperSection11
import Definitions.hex_90.hex_96.Def_C6BipartiteDomination_PaperSection11_2
set_option autoImplicit true
open C6BipartiteDomination
open Finset BigOperators
open Classical
variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V)

theorem C6BipartiteDomination.paper11K4_right_degree_eq_incident_card {D : Finset V}
    (hCan : CanonicalTwoLevelOptimum G D)
    (hmax : ∀ v, degreeTo G Finset.univ v ≤ 6) {u : V} :
    paper11RightDegree (paper11K4Edges G D hCan hmax)
      (paper11K4Supports G D) u =
        (paper11K4IncidentSupports G D hCan hmax u).card := by sorry
