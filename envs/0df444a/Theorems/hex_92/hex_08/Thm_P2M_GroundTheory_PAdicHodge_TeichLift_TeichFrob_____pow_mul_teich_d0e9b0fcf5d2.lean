-- Prove2me | Theorems.hex_92.hex_08.Thm_P2M_GroundTheory_PAdicHodge_TeichLift_TeichFrob_____pow_mul_teich_d0e9b0fcf5d2
-- name    : P2M_GroundTheory_PAdicHodge_TeichLift_TeichFrob_____pow_mul_teich_d0e9b0fcf5d2
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T12:46:05.778557+00:00
-- url     : https://prove2.me/theorems/9208568b-9153-5f1e-88ac-c67b74b70fe3
-- title:
--   P2 M Ground Theory PAdic Hodge Teich Lift Teich Frob     pow mul teich d0e9b0fcf5d2: P2 M Ground Theory PAdic Hodge Teich Lift Teich Frob     pow mul teich d0e9b0fcf5d2
-- statement:
--   The P2 M Ground Theory PAdic Hodge Teich Lift Teich Frob     pow mul teich d0e9b0fcf5d2 construction uses the P2 M Ground Theory PAdic Hodge Teich Lift Teich Frob     pow mul teich d0e9b0fcf5d2 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/ExtRobbaDMRankOne.lean#L119-L121
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/ExtRobbaDMRankOne.lean#L119-L121

import Mathlib
import Definitions.hex_5f.hex_9b.Def_GroundTheory_PAdicHodge_ExtRobbaFrob
import Definitions.hex_ff.hex_13.Def_GroundTheory_PAdicHodge_ExtRobbaDMRankOne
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
open Polynomial Laurent Filter Topology
open GroundTheory.PAdicHodge.TeichLift
variable {p : ℕ} [hp : Fact p.Prime] {L : Type*} [NontriviallyNormedField L] [IsUltrametricDist L]
  [CharP L p] [PerfectRing L p] {Γ : Type*} [CommRing Γ] (T : TeichLift p L Γ)
open GroundTheory.PAdicHodge.TeichLift.TeichFrob
variable {T} (F : T.TeichFrob)

theorem P2M_GroundTheory_PAdicHodge_TeichLift_TeichFrob_____pow_mul_teich_d0e9b0fcf5d2 (n : ℕ) (c : L) :
    F.φ (T.π ^ n * T.teich c) = T.π ^ n * (F.u ^ n * T.teich (c ^ p ^ F.a)) := by sorry

alias «GroundTheory».«PAdicHodge».«TeichLift».«TeichFrob».«φ_π_pow_mul_teich» := P2M_GroundTheory_PAdicHodge_TeichLift_TeichFrob_____pow_mul_teich_d0e9b0fcf5d2
