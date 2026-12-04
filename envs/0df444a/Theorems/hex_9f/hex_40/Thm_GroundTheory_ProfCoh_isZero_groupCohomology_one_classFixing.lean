-- Prove2me | Theorems.hex_9f.hex_40.Thm_GroundTheory_ProfCoh_isZero_groupCohomology_one_classFixing
-- name    : GroundTheory.ProfCoh.isZero_groupCohomology_one_classFixing
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T23:31:06.154671+00:00
-- url     : https://prove2.me/theorems/9f40dc8d-ec5b-5539-8eb1-36d97caa3ba2
-- title:
--   Prof Coh: is Zero group Cohomology one class Fixing
-- statement:
--   The Prof Coh construction uses the is Zero group Cohomology one class Fixing property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/GlobalClassFormation/LevelTower.lean#L34-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/GlobalClassFormation/LevelTower.lean#L34-L37

import Mathlib
import Definitions.hex_83.hex_02.Def_GroundTheory_ProfiniteCohomology_GlobalClassFormation_LevelCyclic
import Definitions.hex_43.hex_4d.Def_GroundTheory_ProfiniteCohomology_LocalClassFormation_OrderInfRes
import Definitions.hex_b7.hex_5b.Def_GroundTheory_GlobalFields_IdeleClassGroup_IdeleClassEquivIdeleClassMapOfComm
import Definitions.hex_f3.hex_e4.Def_GroundTheory_TateCohomology_InfRes
import Definitions.hex_59.hex_72.Def_GroundTheory_ProfiniteCohomology_GlobalClassFormation_LevelTower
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
open CategoryTheory CategoryTheory.Limits GroundTheory.Global NumberField Module IntermediateField
variable (K F M : Type) [Field K] [NumberField K] [Field F] [NumberField F] [Field M]
  [NumberField M] [Algebra K F] [Algebra K M] [Algebra F M] [IsScalarTower K F M]
variable [Normal K F] [IsGalois K M]
omit [NumberField K] [NumberField F] [IsGalois K M]

theorem GroundTheory.ProfCoh.isZero_groupCohomology_one_classFixing
    (h : IsZero (groupCohomology (ideleClassRep F M) 1)) :
    IsZero (groupCohomology (Rep.res (galFixing K F M).subtype (ideleClassRep K M)) 1) := by sorry
