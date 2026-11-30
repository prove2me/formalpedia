-- Prove2me | Theorems.hex_c7.hex_7f.Thm_GroundTheory_PAdicHodge_DMTeich_unit_form_lt_false
-- name    : GroundTheory.PAdicHodge.DMTeich.unit_form_lt_false
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T13:19:23.988125+00:00
-- url     : https://prove2.me/theorems/c77fbd04-46c2-495a-9657-7b0c1fbbc84f
-- title:
--   DMTeich: unit form lt false
-- statement:
--   The DMTeich construction uses the unit form lt false property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/DMTeichBasic.lean#L274-L284
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/DMTeichBasic.lean#L274-L284

import Mathlib
import Definitions.hex_ff.hex_13.Def_GroundTheory_PAdicHodge_ExtRobbaDMRankOne
import Definitions.hex_02.hex_80.Def_GroundTheory_PAdicHodge_SemilinearResidue
import Definitions.hex_f9.hex_18.Def_GroundTheory_PAdicHodge_DMTeichBasic
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory GroundTheory.PAdicHodge
open GroundTheory.PAdicHodge.DMTeich
open TeichLift Finset Matrix
variable {p : ℕ} [hp : Fact p.Prime] {L : Type*} [NontriviallyNormedField L] [IsUltrametricDist L]
  [CharP L p] [PerfectRing L p] {Γ : Type*} [CommRing Γ] {T : TeichLift p L Γ}
variable {F : T.TeichFrob} (U : FixedUnif F)
open FixedUnif
variable {U}

theorem GroundTheory.PAdicHodge.DMTeich.unit_form_lt_false {n m : ℤ} (h : n < m) (u u' : Γˣ)
    (he : U.ϖ ^ n * algebraMap Γ T.B u = U.ϖ ^ m * algebraMap Γ T.B u') : False := by sorry
