-- Prove2me | Theorems.hex_da.hex_05.Thm_GroundTheory_ProfCoh_natCard_groupCohomology_two_ideleClassRep_of_isCyclic
-- name    : GroundTheory.ProfCoh.natCard_groupCohomology_two_ideleClassRep_of_isCyclic
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-02T18:11:52.984524+00:00
-- url     : https://prove2.me/theorems/da052555-27c7-516a-abbb-f7fe5fc21921
-- title:
--   Prof Coh: nat Card group Cohomology two idele Class Rep of is Cyclic
-- statement:
--   The Prof Coh construction uses the nat Card group Cohomology two idele Class Rep of is Cyclic property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/GlobalClassFormation/LevelCyclic.lean#L48-L55
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/GlobalClassFormation/LevelCyclic.lean#L48-L55

import Mathlib
import Definitions.hex_fe.hex_c0.Def_GroundTheory_ProfiniteCohomology_GlobalClassFormation_LevelDefs
import Definitions.hex_ec.hex_04.Def_GroundTheory_GlobalFields_SecondInequality_Cyclic
import Definitions.hex_47.hex_7f.Def_GroundTheory_TateCohomology_HerbrandTate
import Definitions.hex_40.hex_6a.Def_GroundTheory_TateCohomology_Herbrand
import Definitions.hex_83.hex_02.Def_GroundTheory_ProfiniteCohomology_GlobalClassFormation_LevelCyclic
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
open CategoryTheory CategoryTheory.Limits GroundTheory.Global NumberField Module
variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
  [IsGalois K L]
variable [IsCyclic Gal(L/K)]

theorem GroundTheory.ProfCoh.natCard_groupCohomology_two_ideleClassRep_of_isCyclic :
    Nat.card (groupCohomology (ideleClassRep K L) 2) = finrank K L := by sorry
