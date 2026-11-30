-- Prove2me | Theorems.hex_b6.hex_1c.Thm_C6BipartiteDomination_paper11K3_base_resource_eq_owner
-- name    : C6BipartiteDomination.paper11K3_base_resource_eq_owner
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-26T22:01:12.919914+00:00
-- url     : https://prove2.me/theorems/b61c55a2-ba62-4ebe-a395-0f8b31314bf5
-- title:
--   C6 Bipartite Domination: paper11 K3 base resource eq owner
-- statement:
--   The C6 Bipartite Domination construction uses the paper11 K3 base resource eq owner property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/shouanrenhechun/Myproofone/blob/1ea9e19dd469cb34f9a5ab28e2bed848682905bd/C6BipartiteDomination/PaperSection11_2.lean#L873-L885
-- source:
--   https://github.com/shouanrenhechun/Myproofone/blob/1ea9e19dd469cb34f9a5ab28e2bed848682905bd/C6BipartiteDomination/PaperSection11_2.lean#L873-L885

import Definitions.hex_53.hex_d8.Def_C6BipartiteDomination_PaperSection11
import Definitions.hex_90.hex_96.Def_C6BipartiteDomination_PaperSection11_2
set_option autoImplicit true
open C6BipartiteDomination
open Finset BigOperators
open Classical
variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V)

theorem C6BipartiteDomination.paper11K3_base_resource_eq_owner {D : Finset V}
    (hCan : CanonicalTwoLevelOptimum G D)
    (hmax : ∀ v, degreeTo G Finset.univ v ≤ 6) :
    (∑ u ∈ paper11K3RightVertices G D hCan hmax,
      (vertexCharge G D u +
        ∑ q ∈ paper11K3Compensation G D hCan hmax u,
          externalCharge G D q)) =
      ∑ u ∈ paper11K3RightVertices G D hCan hmax,
        paper11OwnerResource G D hCan hmax u := by sorry
