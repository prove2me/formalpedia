-- Prove2me | Theorems.hex_6d.hex_80.Thm_P2M_GroundTheory_PAdicHodge_TeichLift_TeichFrob_edagToTilde__Edag_7a086a15d8bc
-- name    : P2M_GroundTheory_PAdicHodge_TeichLift_TeichFrob_edagToTilde__Edag_7a086a15d8bc
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T08:15:17.810439+00:00
-- url     : https://prove2.me/theorems/6d80bb3a-595b-5579-8f2b-18f7001a23ca
-- title:
--   P2 M Ground Theory PAdic Hodge Teich Lift Teich Frob edag To Tilde  Edag 7a086a15d8bc: P2 M Ground Theory PAdic Hodge Teich Lift Teich Frob edag To Tilde  Edag 7a086a15d8bc
-- statement:
--   The P2 M Ground Theory PAdic Hodge Teich Lift Teich Frob edag To Tilde  Edag 7a086a15d8bc construction uses the P2 M Ground Theory PAdic Hodge Teich Lift Teich Frob edag To Tilde  Edag 7a086a15d8bc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/ExtRobbaTrivialV.lean#L30-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/ExtRobbaTrivialV.lean#L30-L30

import Mathlib
import Definitions.hex_0c.hex_0a.Def_GroundTheory_PAdicHodge_SlopeFiltration
import Definitions.hex_31.hex_0f.Def_GroundTheory_PAdicHodge_ExtRobbaEigen
import Definitions.hex_89.hex_7e.Def_GroundTheory_PAdicHodge_ExtRobbaOrd
import Definitions.hex_4a.hex_c4.Def_GroundTheory_PAdicHodge_DMTeichPow
import Definitions.hex_f9.hex_18.Def_GroundTheory_PAdicHodge_DMTeichBasic
import Definitions.hex_42.hex_b9.Def_GroundTheory_PAdicHodge_ExtRobbaTrivialV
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
open GroundTheory.PAdicHodge.TeichLift
open UniformSpace
variable {p : ℕ} [hp : Fact p.Prime] {L : Type*} [NontriviallyNormedField L] [IsUltrametricDist L]
  [CharP L p] [PerfectRing L p] {Γ : Type*} [CommRing Γ] {T : TeichLift p L Γ}
open GroundTheory.PAdicHodge.TeichLift.TeichFrob
variable (F : T.TeichFrob) [CompleteSpace L]

theorem P2M_GroundTheory_PAdicHodge_TeichLift_TeichFrob_edagToTilde__Edag_7a086a15d8bc : T.edagToTilde (πEdag T) = T.πTilde := by sorry

alias «GroundTheory».«PAdicHodge».«TeichLift».«TeichFrob».«edagToTilde_πEdag» := P2M_GroundTheory_PAdicHodge_TeichLift_TeichFrob_edagToTilde__Edag_7a086a15d8bc
