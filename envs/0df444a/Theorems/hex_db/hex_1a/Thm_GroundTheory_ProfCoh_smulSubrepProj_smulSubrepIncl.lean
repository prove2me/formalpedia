-- Prove2me | Theorems.hex_db.hex_1a.Thm_GroundTheory_ProfCoh_smulSubrepProj_smulSubrepIncl
-- name    : GroundTheory.ProfCoh.smulSubrepProj_smulSubrepIncl
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T09:48:37.375622+00:00
-- url     : https://prove2.me/theorems/db1a3b7c-129c-5c24-8ec1-632bab12308f
-- title:
--   Prof Coh: smul Subrep Proj smul Subrep Incl
-- statement:
--   The Prof Coh construction uses the smul Subrep Proj smul Subrep Incl property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/PoitouTate/Primary.lean#L78-L80
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/PoitouTate/Primary.lean#L78-L80

import Mathlib
import Definitions.hex_c3.hex_6c.Def_GroundTheory_ProfiniteCohomology_PoincarePairs
import Definitions.hex_fd.hex_36.Def_GroundTheory_ProfiniteCohomology_CohomologicalDimension_SubsingletonCohomologyOfPrimaryOfFinite
import Definitions.hex_b6.hex_48.Def_GroundTheory_ProfiniteCohomology_PoitouTate_Primary
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.ProfCoh
open CategoryTheory MonoidalCategory
universe u
attribute [local instance 2000] Rep.hV2
variable {k G : Type u} [CommRing k] [Group G] (M : Rep.{u} k G) (c : k)

theorem GroundTheory.ProfCoh.smulSubrepProj_smulSubrepIncl : smulSubrepProj M c ≫ smulSubrepIncl M c = c • 𝟙 M := by sorry
