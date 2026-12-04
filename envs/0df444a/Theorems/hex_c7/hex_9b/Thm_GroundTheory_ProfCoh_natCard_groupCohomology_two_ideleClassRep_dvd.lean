-- Prove2me | Theorems.hex_c7.hex_9b.Thm_GroundTheory_ProfCoh_natCard_groupCohomology_two_ideleClassRep_dvd
-- name    : GroundTheory.ProfCoh.natCard_groupCohomology_two_ideleClassRep_dvd
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T09:42:59.985693+00:00
-- url     : https://prove2.me/theorems/c79bc11e-da79-5b20-8028-fd0e701dbaf2
-- title:
--   Prof Coh: nat Card group Cohomology two idele Class Rep dvd
-- statement:
--   The Prof Coh construction uses the nat Card group Cohomology two idele Class Rep dvd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/GlobalClassFormation/NatCardGroupCohomologyTwoIdeleClassRepDvd.lean#L95-L144
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/GlobalClassFormation/NatCardGroupCohomologyTwoIdeleClassRepDvd.lean#L95-L144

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

theorem GroundTheory.ProfCoh.natCard_groupCohomology_two_ideleClassRep_dvd :
    Nat.card (groupCohomology (ideleClassRep K L) 2) ∣ finrank K L := by sorry
