-- Prove2me | Theorems.hex_d7.hex_81.Thm_P2M_GroundTheory_ProfCoh_homology__succ_eq_zero_iff_e4b9472ff267
-- name    : P2M_GroundTheory_ProfCoh_homology__succ_eq_zero_iff_e4b9472ff267
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T15:22:31.72928+00:00
-- url     : https://prove2.me/theorems/d781a712-f637-5968-be1f-f4daa3377d84
-- title:
--   P2 M Ground Theory Prof Coh homology  succ eq zero iff e4b9472ff267: P2 M Ground Theory Prof Coh homology  succ eq zero iff e4b9472ff267
-- statement:
--   The P2 M Ground Theory Prof Coh homology  succ eq zero iff e4b9472ff267 construction uses the P2 M Ground Theory Prof Coh homology  succ eq zero iff e4b9472ff267 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/InflationRestriction/DegreeOne.lean#L16-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/InflationRestriction/DegreeOne.lean#L16-L21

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

theorem P2M_GroundTheory_ProfCoh_homology__succ_eq_zero_iff_e4b9472ff267 (n : ℕ) (z : K.cycles (n + 1)) :
    (K.homologyπ (n + 1)).hom z = 0 ↔
      ∃ w : K.X n, (K.d n (n + 1)).hom w = (K.iCycles (n + 1)).hom z := by sorry

alias «GroundTheory».«ProfCoh».«homologyπ_succ_eq_zero_iff» := P2M_GroundTheory_ProfCoh_homology__succ_eq_zero_iff_e4b9472ff267
