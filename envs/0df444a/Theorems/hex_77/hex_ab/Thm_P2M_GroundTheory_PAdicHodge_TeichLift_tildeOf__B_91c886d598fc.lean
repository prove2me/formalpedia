-- Prove2me | Theorems.hex_77.hex_ab.Thm_P2M_GroundTheory_PAdicHodge_TeichLift_tildeOf__B_91c886d598fc
-- name    : P2M_GroundTheory_PAdicHodge_TeichLift_tildeOf__B_91c886d598fc
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T08:34:42.570252+00:00
-- url     : https://prove2.me/theorems/77abc00b-16aa-5cd4-ac71-4b57d4edf207
-- title:
--   P2 M Ground Theory PAdic Hodge Teich Lift tilde Of  B 91c886d598fc: P2 M Ground Theory PAdic Hodge Teich Lift tilde Of  B 91c886d598fc
-- statement:
--   The P2 M Ground Theory PAdic Hodge Teich Lift tilde Of  B 91c886d598fc construction uses the P2 M Ground Theory PAdic Hodge Teich Lift tilde Of  B 91c886d598fc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/ExtRobbaFixedBridge.lean#L46-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/ExtRobbaFixedBridge.lean#L46-L48

import Mathlib
import Definitions.hex_41.hex_0a.Def_GroundTheory_PAdicHodge_ExtRobbaFixedTerm
import Definitions.hex_ab.hex_d3.Def_GroundTheory_PAdicHodge_ExtRobbaFixedSum
import Definitions.hex_97.hex_f2.Def_GroundTheory_PAdicHodge_ExtRobbaFixedBridge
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
open Laurent Filter Topology UniformSpace
open GroundTheory.PAdicHodge.TeichLift
variable {p : ℕ} [hp : Fact p.Prime] {L : Type*} [NontriviallyNormedField L] [IsUltrametricDist L]
  [CharP L p] [PerfectRing L p] {Γ : Type*} [CommRing Γ] (T : TeichLift p L Γ)
variable {T}

theorem P2M_GroundTheory_PAdicHodge_TeichLift_tildeOf__B_91c886d598fc : T.tildeOf T.πB convAll_πB = T.πTilde := by sorry

alias «GroundTheory».«PAdicHodge».«TeichLift».«tildeOf_πB» := P2M_GroundTheory_PAdicHodge_TeichLift_tildeOf__B_91c886d598fc
