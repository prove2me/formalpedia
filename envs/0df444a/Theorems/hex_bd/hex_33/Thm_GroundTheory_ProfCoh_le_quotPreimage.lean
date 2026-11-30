-- Prove2me | Theorems.hex_bd.hex_33.Thm_GroundTheory_ProfCoh_le_quotPreimage
-- name    : GroundTheory.ProfCoh.le_quotPreimage
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T11:29:32.031395+00:00
-- url     : https://prove2.me/theorems/bd33bfb9-3aea-5764-877d-a9d65369b099
-- title:
--   Prof Coh: le quot Preimage
-- statement:
--   The Prof Coh construction uses the le quot Preimage property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/ClassFormations/Quotient.lean#L100-L104
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/ClassFormations/Quotient.lean#L100-L104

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

theorem GroundTheory.ProfCoh.le_quotPreimage (hVU : V ≤ U) (S : Subgroup (U ⧸ V.subgroupOf U)) :
    V ≤ quotPreimage U V S := by sorry
