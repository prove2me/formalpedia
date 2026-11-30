-- Prove2me | Theorems.hex_c1.hex_a0.Thm_GroundTheory_PAdicHodge_TeichLift_eq_num_mul
-- name    : GroundTheory.PAdicHodge.TeichLift.eq_num_mul
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T13:05:23.056028+00:00
-- url     : https://prove2.me/theorems/c1a02123-b89b-4904-bb3e-f2bc7252fb59
-- title:
--   Teich Lift: eq num mul
-- statement:
--   The Teich Lift construction uses the eq num mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/ExtRobbaDMSplit.lean#L66-L68
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/ExtRobbaDMSplit.lean#L66-L68

import Mathlib
import Definitions.hex_60.hex_9e.Def_GroundTheory_PAdicHodge_ExtRobbaDMLinear
import Definitions.hex_d4.hex_86.Def_GroundTheory_PAdicHodge_ExtRobbaDMSplit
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
open Laurent Filter Topology
open GroundTheory.PAdicHodge.TeichLift
variable {p : ℕ} [hp : Fact p.Prime] {L : Type*} [NontriviallyNormedField L] [IsUltrametricDist L]
  [CharP L p] [PerfectRing L p] {Γ : Type*} [CommRing Γ] (T : TeichLift p L Γ)

theorem GroundTheory.PAdicHodge.TeichLift.eq_num_mul (b : T.B) :
    b = algebraMap Γ T.B (T.num b) * IsLocalization.Away.invSelf T.π ^ T.den b := by sorry
