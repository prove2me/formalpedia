-- Prove2me | Theorems.hex_4d.hex_58.Thm_GroundTheory_ProfCoh_isZero_groupCohomology_one_galUnits
-- name    : GroundTheory.ProfCoh.isZero_groupCohomology_one_galUnits
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T09:00:34.192296+00:00
-- url     : https://prove2.me/theorems/4d582a50-331b-529d-884d-59c3bd5ac7b4
-- title:
--   Prof Coh: is Zero group Cohomology one gal Units
-- statement:
--   The Prof Coh construction uses the is Zero group Cohomology one gal Units property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/GaloisCohomology/IsZeroGroupCohomologyQuotientToInvariantsGalAdd.lean#L131-L142
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/GaloisCohomology/IsZeroGroupCohomologyQuotientToInvariantsGalAdd.lean#L131-L142

import Mathlib
import Definitions.hex_af.hex_8d.Def_GroundTheory_ProfiniteCohomology_Colimit
import Definitions.hex_45.hex_49.Def_GroundTheory_ProfiniteCohomology_AdditiveHilbert
import Definitions.hex_69.hex_f3.Def_GroundTheory_ProfiniteCohomology_GaloisCohomology_UnitsInflationCochainsFHomApply
import Definitions.hex_57.hex_27.Def_GroundTheory_ProfiniteCohomology_GaloisCohomology_IsZeroGroupCohomologyQuotientToInvariantsGalAdd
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
open CategoryTheory CategoryTheory.Limits groupCohomology IntermediateField
universe u
variable {K L : Type u} [Field K] [Field L] [Algebra K L]

theorem GroundTheory.ProfCoh.isZero_groupCohomology_one_galUnits (K E : Type u) [Field K] [Field E] [Algebra K E]
    [FiniteDimensional K E] : IsZero (groupCohomology (galUnits.{u} K E) 1) := by sorry
