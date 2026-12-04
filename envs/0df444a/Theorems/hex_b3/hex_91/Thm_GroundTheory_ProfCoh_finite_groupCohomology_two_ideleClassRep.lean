-- Prove2me | Theorems.hex_b3.hex_91.Thm_GroundTheory_ProfCoh_finite_groupCohomology_two_ideleClassRep
-- name    : GroundTheory.ProfCoh.finite_groupCohomology_two_ideleClassRep
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T09:50:20.052716+00:00
-- url     : https://prove2.me/theorems/b391e0d7-0264-5200-8a67-72ffc41c001d
-- title:
--   Prof Coh: finite group Cohomology two idele Class Rep
-- statement:
--   The Prof Coh construction uses the finite group Cohomology two idele Class Rep property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/GlobalClassFormation/NatCardGroupCohomologyTwoIdeleClassRepDvd.lean#L146-L149
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/GlobalClassFormation/NatCardGroupCohomologyTwoIdeleClassRepDvd.lean#L146-L149

import Mathlib
import Definitions.hex_59.hex_72.Def_GroundTheory_ProfiniteCohomology_GlobalClassFormation_LevelTower
import Definitions.hex_68.hex_0f.Def_GroundTheory_TateCohomology_TateResEqZeroOfNsmulEqZero
import Definitions.hex_57.hex_4e.Def_GroundTheory_TateCohomology_ResCoresPos
import Definitions.hex_41.hex_97.Def_GroundTheory_TateCohomology_Annihilation
import Definitions.hex_37.hex_03.Def_GroundTheory_ProfiniteCohomology_GlobalClassFormation_NatCardGroupCohomologyTwoIdeleClassRepDvd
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
variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
variable [IsGalois K L]

theorem GroundTheory.ProfCoh.finite_groupCohomology_two_ideleClassRep :
    Finite (groupCohomology (ideleClassRep K L) 2) := by sorry
