-- Prove2me | Theorems.hex_c4.hex_57.Thm_GroundTheory_ProfCoh_comp_vecCons_mk
-- name    : GroundTheory.ProfCoh.comp_vecCons_mk
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T21:43:01.3446+00:00
-- url     : https://prove2.me/theorems/c457c32d-e6d3-5771-8020-b4710c87d58e
-- title:
--   Prof Coh: comp vec Cons mk
-- statement:
--   The Prof Coh construction uses the comp vec Cons mk property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/InflationRestriction/FiveTerm.lean#L164-L167
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/InflationRestriction/FiveTerm.lean#L164-L167

import Mathlib
import Definitions.hex_81.hex_df.Def_GroundTheory_ProfiniteCohomology_InflationRestriction_Transgression
import Definitions.hex_4f.hex_85.Def_GroundTheory_ProfiniteCohomology_InflationRestriction_FiveTerm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.ProfCoh
open CategoryTheory
universe u
variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (A : Rep.{u} k G) [IsDiscreteRep A] (N : Subgroup G) [N.Normal]
variable [CompactSpace G] [TotallyDisconnectedSpace G] (hN : IsClosed (N : Set G))
omit [CompactSpace G] [TotallyDisconnectedSpace G]

theorem GroundTheory.ProfCoh.comp_vecCons_mk (g h : G) :
    (⇑(QuotientGroup.mk' N) ∘ ![g, h]) = ![(g : G ⧸ N), (h : G ⧸ N)] := by sorry
