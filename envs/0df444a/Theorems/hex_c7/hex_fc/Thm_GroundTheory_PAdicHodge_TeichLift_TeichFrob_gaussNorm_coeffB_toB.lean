-- Prove2me | Theorems.hex_c7.hex_fc.Thm_GroundTheory_PAdicHodge_TeichLift_TeichFrob_gaussNorm_coeffB_toB
-- name    : GroundTheory.PAdicHodge.TeichLift.TeichFrob.gaussNorm_coeffB_toB
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T12:57:28.9924+00:00
-- url     : https://prove2.me/theorems/c7fc012b-1978-473c-a4bf-d43f7ed06a68
-- title:
--   Teich Frob: gauss Norm coeff B to B
-- statement:
--   The Teich Frob construction uses the gauss Norm coeff B to B property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/ExtRobbaFrob.lean#L458-L475
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/ExtRobbaFrob.lean#L458-L475

import Mathlib
import Definitions.hex_4a.hex_d7.Def_GroundTheory_PAdicHodge_ExtRobbaBounded
import Definitions.hex_5f.hex_9b.Def_GroundTheory_PAdicHodge_ExtRobbaFrob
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
open GroundTheory.PAdicHodge.TeichLift.TeichFrob
variable {T} (F : T.TeichFrob)

theorem GroundTheory.PAdicHodge.TeichLift.TeichFrob.gaussNorm_coeffB_toB {σ : ℝ} (hσ0 : 0 < σ) (hσ1 : σ < 1) {b : T.B}
    (hb : ConvergesAt (T.coeffB b) σ) :
    gaussNorm (T.coeffB (F.toB b)) (σ ^ p ^ F.a) = gaussNorm (T.coeffB b) σ ^ p ^ F.a := by sorry
