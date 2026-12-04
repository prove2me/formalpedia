-- Prove2me | Theorems.hex_64.hex_5e.Thm_GroundTheory_ProfCoh_cochainsMap_galRestrictOfLE_comp_unitsInflationCochains
-- name    : GroundTheory.ProfCoh.cochainsMap_galRestrictOfLE_comp_unitsInflationCochains
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T13:48:59.123685+00:00
-- url     : https://prove2.me/theorems/645ee54f-9ff5-5840-9127-1b5752e41e5d
-- title:
--   Prof Coh: cochains Map gal Restrict Of LE comp units Inflation Cochains
-- statement:
--   The Prof Coh construction uses the cochains Map gal Restrict Of LE comp units Inflation Cochains property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/GaloisCohomology/BrauerInflation.lean#L140-L153
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/GaloisCohomology/BrauerInflation.lean#L140-L153

import Mathlib
import Definitions.hex_f3.hex_e4.Def_GroundTheory_TateCohomology_InfRes
import Definitions.hex_af.hex_8d.Def_GroundTheory_ProfiniteCohomology_Colimit
import Definitions.hex_1f.hex_35.Def_GroundTheory_ProfiniteCohomology_GaloisCohomology_Brauer
import Definitions.hex_57.hex_27.Def_GroundTheory_ProfiniteCohomology_GaloisCohomology_IsZeroGroupCohomologyQuotientToInvariantsGalAdd
import Definitions.hex_d1.hex_2e.Def_GroundTheory_ProfiniteCohomology_GaloisCohomology_BrauerInflationDefs
import Definitions.hex_77.hex_ec.Def_GroundTheory_ProfiniteCohomology_GaloisCohomology_BrauerInflation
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
open CategoryTheory Limits groupCohomology IntermediateField
universe u
variable {K L : Type u} [Field K] [Field L] [Algebra K L] {E F : IntermediateField K L}
  (h : E ≤ F)
variable [IsGalois K L]

theorem GroundTheory.ProfCoh.cochainsMap_galRestrictOfLE_comp_unitsInflationCochains [FiniteDimensional K E]
    [Normal K E] [FiniteDimensional K F] [Normal K F] :
    groupCohomology.cochainsMap (galRestrictOfLE h) (unitsOfLE h) ≫ unitsInflationCochains F =
      unitsInflationCochains E := by sorry
