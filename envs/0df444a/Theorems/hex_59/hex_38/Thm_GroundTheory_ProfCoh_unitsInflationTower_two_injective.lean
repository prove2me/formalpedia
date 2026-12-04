-- Prove2me | Theorems.hex_59.hex_38.Thm_GroundTheory_ProfCoh_unitsInflationTower_two_injective
-- name    : GroundTheory.ProfCoh.unitsInflationTower_two_injective
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T13:48:56.209466+00:00
-- url     : https://prove2.me/theorems/5938359a-5b30-5c4a-864d-06c25e2407e8
-- title:
--   Prof Coh: units Inflation Tower two injective
-- statement:
--   The Prof Coh construction uses the units Inflation Tower two injective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/GaloisCohomology/BrauerInflation.lean#L113-L117
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/GaloisCohomology/BrauerInflation.lean#L113-L117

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
variable (K E F : Type u) [Field K] [Field E] [Field F] [Algebra K E] [Algebra K F] [Algebra E F]
  [IsScalarTower K E F] [Normal K E]

theorem GroundTheory.ProfCoh.unitsInflationTower_two_injective [FiniteDimensional K F] [IsGalois K F] :
    Function.Injective (unitsInflationTower K E F 2).hom := by sorry
