-- Prove2me | Theorems.hex_62.hex_63.Thm_GroundTheory_PAdicHodge_TeichLift_TeichFrob_gaussNorm_toB_iterate_le
-- name    : GroundTheory.PAdicHodge.TeichLift.TeichFrob.gaussNorm_toB_iterate_le
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T13:25:28.216094+00:00
-- url     : https://prove2.me/theorems/62630d97-62bc-4e56-9be1-358fcb15e94a
-- title:
--   Teich Frob: gauss Norm to B iterate le
-- statement:
--   The Teich Frob construction uses the gauss Norm to B iterate le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/ExtRobbaDMForward.lean#L155-L164
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/ExtRobbaDMForward.lean#L155-L164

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

theorem GroundTheory.PAdicHodge.TeichLift.TeichFrob.gaussNorm_toB_iterate_le {w : T.B} {θ : ℝ} (hθ0 : 0 ≤ θ)
    (hw : ∀ n, ‖T.coeffB w n‖ ≤ θ) (k : ℕ) {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    ConvergesAt (T.coeffB ((⇑F.toB)^[k] w)) ρ ∧
      gaussNorm (T.coeffB ((⇑F.toB)^[k] w)) ρ ≤
        θ ^ ((p ^ F.a) ^ k - 1) * gaussNorm (T.coeffB w) ρ := by sorry
