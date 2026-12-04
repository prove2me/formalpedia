-- Prove2me | Theorems.hex_54.hex_5a.Thm_GroundTheory_ProfCoh_galUnits_inflation_two_injective
-- name    : GroundTheory.ProfCoh.galUnits_inflation_two_injective
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T17:07:34.616785+00:00
-- url     : https://prove2.me/theorems/545a288c-6eea-5577-8351-5818682e5c8f
-- title:
--   Prof Coh: gal Units inflation two injective
-- statement:
--   The Prof Coh construction uses the gal Units inflation two injective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/CyclicCupBrauer.lean#L92-L96
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/CyclicCupBrauer.lean#L92-L96

import Mathlib
import Definitions.hex_23.hex_0b.Def_GroundTheory_ProfiniteCohomology_CyclicCupProf
import Definitions.hex_77.hex_ec.Def_GroundTheory_ProfiniteCohomology_GaloisCohomology_BrauerInflation
import Definitions.hex_b9.hex_68.Def_GroundTheory_ProfiniteCohomology_InflationRestriction
import Definitions.hex_e0.hex_da.Def_GroundTheory_ProfiniteCohomology_CyclicCupBrauer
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
open CategoryTheory groupCohomology GroundTheory.GroupCoh IntermediateField
variable {K L : Type} [Field K] [Field L] [Algebra K L] [IsGalois K L]

theorem GroundTheory.ProfCoh.galUnits_inflation_two_injective (U : OpenNormalSubgroup Gal(L/K)) :
    Function.Injective (inflation (galUnits.{0} K L) U 2).hom := by sorry
