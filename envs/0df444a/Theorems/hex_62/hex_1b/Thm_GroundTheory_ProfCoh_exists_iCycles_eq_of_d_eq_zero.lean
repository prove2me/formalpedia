-- Prove2me | Theorems.hex_62.hex_1b.Thm_GroundTheory_ProfCoh_exists_iCycles_eq_of_d_eq_zero
-- name    : GroundTheory.ProfCoh.exists_iCycles_eq_of_d_eq_zero
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T11:18:18.009863+00:00
-- url     : https://prove2.me/theorems/621b379f-b4e5-5450-8736-22fc65135fa4
-- title:
--   Prof Coh: exists i Cycles eq of d eq zero
-- statement:
--   The Prof Coh construction uses the exists i Cycles eq of d eq zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/InflationRestriction/DegreeOne.lean#L23-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/InflationRestriction/DegreeOne.lean#L23-L27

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

theorem GroundTheory.ProfCoh.exists_iCycles_eq_of_d_eq_zero (n : ℕ) (x : K.X n) (hx : (K.d n (n + 1)).hom x = 0) :
    ∃ z : K.cycles n, (K.iCycles n).hom z = x := by sorry
