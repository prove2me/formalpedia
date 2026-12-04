-- Prove2me | Theorems.hex_69.hex_ac.Thm_GroundTheory_ProfCoh_unitsInflation_two_injective_of_eq
-- name    : GroundTheory.ProfCoh.unitsInflation_two_injective_of_eq
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T13:48:58.116208+00:00
-- url     : https://prove2.me/theorems/69aceac5-2718-58dc-9242-b60068a557eb
-- title:
--   Prof Coh: units Inflation two injective of eq
-- statement:
--   The Prof Coh construction uses the units Inflation two injective of eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/GaloisCohomology/BrauerInflation.lean#L215-L220
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/GaloisCohomology/BrauerInflation.lean#L215-L220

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
variable {K L : Type u} [Field K] [Field L] [Algebra K L] [IsGalois K L]

theorem GroundTheory.ProfCoh.unitsInflation_two_injective_of_eq {E F : IntermediateField K L} [FiniteDimensional K E]
    [Normal K E] [FiniteDimensional K F] [Normal K F] (hEF : E = F)
    (hE : Function.Injective (unitsInflation E 2).hom) :
    Function.Injective (unitsInflation F 2).hom := by sorry
