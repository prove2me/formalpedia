-- Prove2me | Theorems.hex_a2.hex_0f.Thm_GroundTheory_PAdicHodge_TeichLift_TeichFrob_gaussNorm_toB_iterate
-- name    : GroundTheory.PAdicHodge.TeichLift.TeichFrob.gaussNorm_toB_iterate
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T13:40:48.551194+00:00
-- url     : https://prove2.me/theorems/a20f9ae4-4042-5efd-a9bd-d17b06def89e
-- title:
--   Teich Frob: gauss Norm to B iterate
-- statement:
--   The Teich Frob construction uses the gauss Norm to B iterate property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/ExtRobbaDMForward.lean#L141-L153
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/ExtRobbaDMForward.lean#L141-L153

import Mathlib
import Definitions.hex_d4.hex_86.Def_GroundTheory_PAdicHodge_ExtRobbaDMSplit
import Definitions.hex_5c.hex_c4.Def_GroundTheory_PAdicHodge_ExtRobbaDMForward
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
open Laurent Filter Topology
open GroundTheory.PAdicHodge.TeichLift
variable {p : ℕ} [hp : Fact p.Prime] {L : Type*} [NontriviallyNormedField L] [IsUltrametricDist L]
  [CharP L p] [PerfectRing L p] {Γ : Type*} [CommRing Γ] {T : TeichLift p L Γ}
open GroundTheory.PAdicHodge.TeichLift.TeichFrob
variable (F : T.TeichFrob)

theorem GroundTheory.PAdicHodge.TeichLift.TeichFrob.gaussNorm_toB_iterate {z : T.B} {σ : ℝ} (hσ0 : 0 < σ) (hσ1 : σ < 1)
    (hz : ConvergesAt (T.coeffB z) σ) (k : ℕ) :
    ConvergesAt (T.coeffB ((⇑F.toB)^[k] z)) (σ ^ (p ^ F.a) ^ k) ∧
      gaussNorm (T.coeffB ((⇑F.toB)^[k] z)) (σ ^ (p ^ F.a) ^ k) =
        gaussNorm (T.coeffB z) σ ^ (p ^ F.a) ^ k := by sorry
