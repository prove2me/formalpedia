-- Prove2me | Theorems.hex_4a.hex_0e.Thm_GroundTheory_ProfCoh_iCycles_injective
-- name    : GroundTheory.ProfCoh.iCycles_injective
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T14:54:32.931109+00:00
-- url     : https://prove2.me/theorems/4a0e3906-df28-4ccc-a7bc-660c553ee695
-- title:
--   Prof Coh: i Cycles injective
-- statement:
--   The Prof Coh construction uses the i Cycles injective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/InflationRestriction/DegreeOne.lean#L32-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/InflationRestriction/DegreeOne.lean#L32-L33

import Mathlib
import Definitions.hex_5e.hex_33.Def_GroundTheory_ProfiniteCohomology_CohomologyFunctoriality_Naturality
import Definitions.hex_85.hex_b9.Def_GroundTheory_ProfiniteCohomology_FilteredHomology
import Definitions.hex_8b.hex_20.Def_GroundTheory_ProfiniteCohomology_InflationRestriction_DegreeOne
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
open CategoryTheory Limits groupCohomology
universe u
variable {R : Type u} [Ring R] (K : CochainComplex (ModuleCat.{u} R) ℕ)

theorem GroundTheory.ProfCoh.iCycles_injective (n : ℕ) : Function.Injective (K.iCycles n).hom := by sorry
