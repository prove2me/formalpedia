-- Prove2me | Theorems.hex_61.hex_fc.Thm_GroundTheory_ProfCoh_discreteTopology_quot
-- name    : GroundTheory.ProfCoh.discreteTopology_quot
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T14:54:04.936057+00:00
-- url     : https://prove2.me/theorems/61fc3172-6ae1-57a2-b498-834acefaa586
-- title:
--   Prof Coh: discrete Topology quot
-- statement:
--   The Prof Coh construction uses the discrete Topology quot property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/ClassFormations/Quotient.lean#L177-L179
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/ClassFormations/Quotient.lean#L177-L179

import Mathlib
import Definitions.hex_22.hex_eb.Def_GroundTheory_ProfiniteCohomology_ClassFormations_IsIsoCohomologyMapAlongResSubgroupOfHom
import Definitions.hex_5a.hex_85.Def_GroundTheory_ProfiniteCohomology_ClassFormations_Quotient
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
variable {k G : Type u} [CommRing k] [Group G]
variable (U V : Subgroup G) [(V.subgroupOf U).Normal]
variable {U V}
attribute [instance] normal_subgroupOf_quotPreimage
variable [TopologicalSpace G] [IsTopologicalGroup G]
omit [(V.subgroupOf U).Normal]

theorem GroundTheory.ProfCoh.discreteTopology_quot (hV : IsOpen (V : Set G)) :
    DiscreteTopology (U ⧸ V.subgroupOf U) := by sorry
