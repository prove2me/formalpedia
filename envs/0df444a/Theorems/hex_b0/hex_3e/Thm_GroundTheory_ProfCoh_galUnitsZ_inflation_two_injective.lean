-- Prove2me | Theorems.hex_b0.hex_3e.Thm_GroundTheory_ProfCoh_galUnitsZ_inflation_two_injective
-- name    : GroundTheory.ProfCoh.galUnitsZ_inflation_two_injective
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T17:07:34.952941+00:00
-- url     : https://prove2.me/theorems/b03e3aaf-7f2c-5d1e-afc5-bed746ed86b6
-- title:
--   Prof Coh: gal Units Z inflation two injective
-- statement:
--   The Prof Coh construction uses the gal Units Z inflation two injective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/CyclicCupBrauer.lean#L98-L124
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/CyclicCupBrauer.lean#L98-L124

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

theorem GroundTheory.ProfCoh.galUnitsZ_inflation_two_injective (U : OpenNormalSubgroup Gal(L/K)) :
    Function.Injective (inflation (galUnitsZ K L) U 2).hom := by sorry
