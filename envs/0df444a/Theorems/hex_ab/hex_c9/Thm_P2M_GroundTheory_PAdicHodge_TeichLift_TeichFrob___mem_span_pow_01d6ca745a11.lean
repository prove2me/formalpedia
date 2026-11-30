-- Prove2me | Theorems.hex_ab.hex_c9.Thm_P2M_GroundTheory_PAdicHodge_TeichLift_TeichFrob___mem_span_pow_01d6ca745a11
-- name    : P2M_GroundTheory_PAdicHodge_TeichLift_TeichFrob___mem_span_pow_01d6ca745a11
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T12:38:25.534357+00:00
-- url     : https://prove2.me/theorems/abc9e056-55d4-5fd4-868d-f6827c8a5b21
-- title:
--   P2 M Ground Theory PAdic Hodge Teich Lift Teich Frob   mem span pow 01d6ca745a11: P2 M Ground Theory PAdic Hodge Teich Lift Teich Frob   mem span pow 01d6ca745a11
-- statement:
--   The P2 M Ground Theory PAdic Hodge Teich Lift Teich Frob   mem span pow 01d6ca745a11 construction uses the P2 M Ground Theory PAdic Hodge Teich Lift Teich Frob   mem span pow 01d6ca745a11 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/ExtRobbaDMRankOne.lean#L123-L127
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/ExtRobbaDMRankOne.lean#L123-L127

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

theorem P2M_GroundTheory_PAdicHodge_TeichLift_TeichFrob___mem_span_pow_01d6ca745a11 {x : Γ} {n : ℕ} (hx : x ∈ Ideal.span {T.π ^ n}) :
    F.φ x ∈ Ideal.span {T.π ^ n} := by sorry

alias «GroundTheory».«PAdicHodge».«TeichLift».«TeichFrob».«φ_mem_span_pow» := P2M_GroundTheory_PAdicHodge_TeichLift_TeichFrob___mem_span_pow_01d6ca745a11
