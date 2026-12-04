-- Prove2me | Theorems.hex_cd.hex_49.Thm_GroundTheory_ProfCoh_sum_smulSubrepPairProj_incl
-- name    : GroundTheory.ProfCoh.sum_smulSubrepPairProj_incl
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T09:48:42.520313+00:00
-- url     : https://prove2.me/theorems/cd491ad7-1b42-52a2-afe5-dbd0972ea415
-- title:
--   Prof Coh: sum smul Subrep Pair Proj incl
-- statement:
--   The Prof Coh construction uses the sum smul Subrep Pair Proj incl property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/PoitouTate/Primary.lean#L95-L99
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/PoitouTate/Primary.lean#L95-L99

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

theorem GroundTheory.ProfCoh.sum_smulSubrepPairProj_incl (c₀ c₁ : k) (hc : c₀ + c₁ = 1) :
    ∑ j, smulSubrepPairProj M c₀ c₁ j ≫ smulSubrepPairIncl M c₀ c₁ j = 𝟙 M := by sorry
