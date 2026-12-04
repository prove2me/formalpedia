-- Prove2me | Theorems.hex_d6.hex_f7.Thm_GroundTheory_ProfCoh_natCard_groupCohomology_two_galUnits
-- name    : GroundTheory.ProfCoh.natCard_groupCohomology_two_galUnits
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T23:05:13.251859+00:00
-- url     : https://prove2.me/theorems/d6f7299c-c289-5ab4-b746-9f5ecdb45121
-- title:
--   Prof Coh: nat Card group Cohomology two gal Units
-- statement:
--   The Prof Coh construction uses the nat Card group Cohomology two gal Units property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/LocalClassFormation/FinrankLeNatCardGroupCohomologyTwoGalUnits.lean#L164-L167
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/LocalClassFormation/FinrankLeNatCardGroupCohomologyTwoGalUnits.lean#L164-L167

import Mathlib
import Definitions.hex_43.hex_4d.Def_GroundTheory_ProfiniteCohomology_LocalClassFormation_OrderInfRes
import Definitions.hex_e3.hex_a8.Def_GroundTheory_ProfiniteCohomology_LocalClassFormation_OrderScalars
import Definitions.hex_c8.hex_00.Def_GroundTheory_ProfiniteCohomology_LocalClassFormation_UnramifiedRes
import Definitions.hex_40.hex_6f.Def_GroundTheory_LocalFields_UnramifiedExistence
import Definitions.hex_0c.hex_c8.Def_GroundTheory_LocalFields_FiniteExtension
import Definitions.hex_e1.hex_ee.Def_GroundTheory_ProfiniteCohomology_LocalClassFormation_FinrankLeNatCardGroupCohomologyTwoGalUnits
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
open CategoryTheory CategoryTheory.Limits groupCohomology GroundTheory.LocalField ValuativeRel
  IntermediateField
variable {K L : Type} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K]
  [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
  [Algebra K L] [ValuativeExtension K L] [FiniteDimensional K L] [IsGalois K L]

theorem GroundTheory.ProfCoh.natCard_groupCohomology_two_galUnits :
    Nat.card (groupCohomology (galUnits K L) 2) = Module.finrank K L := by sorry
