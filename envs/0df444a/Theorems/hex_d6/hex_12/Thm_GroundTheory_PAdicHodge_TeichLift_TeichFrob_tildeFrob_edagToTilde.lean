-- Prove2me | Theorems.hex_d6.hex_12.Thm_GroundTheory_PAdicHodge_TeichLift_TeichFrob_tildeFrob_edagToTilde
-- name    : GroundTheory.PAdicHodge.TeichLift.TeichFrob.tildeFrob_edagToTilde
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T08:18:45.827856+00:00
-- url     : https://prove2.me/theorems/d612347d-9199-587e-8f10-e21507fea166
-- title:
--   Teich Frob: tilde Frob edag To Tilde
-- statement:
--   The Teich Frob construction uses the tilde Frob edag To Tilde property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/ExtRobbaUnion.lean#L321-L331
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/ExtRobbaUnion.lean#L321-L331

import Mathlib
import Definitions.hex_2e.hex_1b.Def_GroundTheory_PAdicHodge_ExtRobbaComplete
import Definitions.hex_5f.hex_9b.Def_GroundTheory_PAdicHodge_ExtRobbaFrob
import Definitions.hex_ee.hex_3d.Def_GroundTheory_PAdicHodge_ExtRobbaUnion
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
open GroundTheory GroundTheory.PAdicHodge
open GroundTheory.PAdicHodge.TeichLift
open Laurent Filter Topology UniformSpace
variable {p : ℕ} [hp : Fact p.Prime] {L : Type*} [NontriviallyNormedField L] [IsUltrametricDist L]
  [CharP L p] [PerfectRing L p] {Γ : Type*} [CommRing Γ] (T : TeichLift p L Γ)
open GroundTheory.PAdicHodge.TeichLift.TeichFrob
variable {T} (F : T.TeichFrob)

theorem GroundTheory.PAdicHodge.TeichLift.TeichFrob.tildeFrob_edagToTilde (b : T.Edag) :
    F.tildeFrob (T.edagToTilde b) = T.edagToTilde (F.edagEquiv b) := by sorry
