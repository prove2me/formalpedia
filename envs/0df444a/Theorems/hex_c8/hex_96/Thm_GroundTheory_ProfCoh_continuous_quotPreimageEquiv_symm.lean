-- Prove2me | Theorems.hex_c8.hex_96.Thm_GroundTheory_ProfCoh_continuous_quotPreimageEquiv_symm
-- name    : GroundTheory.ProfCoh.continuous_quotPreimageEquiv_symm
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T03:50:36.119113+00:00
-- url     : https://prove2.me/theorems/c896f91d-16dc-573c-a02d-2f45c6cc9366
-- title:
--   Prof Coh: continuous quot Preimage Equiv symm
-- statement:
--   The Prof Coh construction uses the continuous quot Preimage Equiv symm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/ClassFormations/Quotient.lean#L181-L185
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/ClassFormations/Quotient.lean#L181-L185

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

theorem GroundTheory.ProfCoh.continuous_quotPreimageEquiv_symm (hV : IsOpen (V : Set G))
    (S : Subgroup (U ⧸ V.subgroupOf U)) :
    Continuous (quotPreimageEquiv S).symm.toMonoidHom := by sorry
