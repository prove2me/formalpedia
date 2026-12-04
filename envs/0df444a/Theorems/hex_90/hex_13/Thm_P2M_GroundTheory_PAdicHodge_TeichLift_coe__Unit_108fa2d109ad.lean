-- Prove2me | Theorems.hex_90.hex_13.Thm_P2M_GroundTheory_PAdicHodge_TeichLift_coe__Unit_108fa2d109ad
-- name    : P2M_GroundTheory_PAdicHodge_TeichLift_coe__Unit_108fa2d109ad
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T08:40:49.102529+00:00
-- url     : https://prove2.me/theorems/90134ebc-8a3e-544c-ab44-eaaa9e02ad3c
-- title:
--   P2 M Ground Theory PAdic Hodge Teich Lift coe  Unit 108fa2d109ad: P2 M Ground Theory PAdic Hodge Teich Lift coe  Unit 108fa2d109ad
-- statement:
--   The P2 M Ground Theory PAdic Hodge Teich Lift coe  Unit 108fa2d109ad construction uses the P2 M Ground Theory PAdic Hodge Teich Lift coe  Unit 108fa2d109ad property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/ExtRobbaTrivialUnits.lean#L47-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/ExtRobbaTrivialUnits.lean#L47-L47

import Mathlib
import Definitions.hex_d9.hex_7d.Def_GroundTheory_PAdicHodge_ExtRobbaTrivialSB
import Definitions.hex_a6.hex_85.Def_GroundTheory_PAdicHodge_ExtRobbaTrivialUnits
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
open Module PhiModule
open GroundTheory.PAdicHodge.TeichLift
variable {p : ℕ} [hp : Fact p.Prime] {L : Type*} [NontriviallyNormedField L] [IsUltrametricDist L]
  [CharP L p] [PerfectRing L p] {Γ : Type*} [CommRing Γ] {T : TeichLift p L Γ}
  [CompleteSpace L]

theorem P2M_GroundTheory_PAdicHodge_TeichLift_coe__Unit_108fa2d109ad : ((πUnit T : T.RobbaTildeˣ) : T.RobbaTilde) = T.πTilde := by sorry

alias «GroundTheory».«PAdicHodge».«TeichLift».«coe_πUnit» := P2M_GroundTheory_PAdicHodge_TeichLift_coe__Unit_108fa2d109ad
