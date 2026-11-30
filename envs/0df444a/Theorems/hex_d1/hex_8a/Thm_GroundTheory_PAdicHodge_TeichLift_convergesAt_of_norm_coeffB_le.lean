-- Prove2me | Theorems.hex_d1.hex_8a.Thm_GroundTheory_PAdicHodge_TeichLift_convergesAt_of_norm_coeffB_le
-- name    : GroundTheory.PAdicHodge.TeichLift.convergesAt_of_norm_coeffB_le
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T13:28:31.378872+00:00
-- url     : https://prove2.me/theorems/d18ad99f-1a9d-5153-9a8d-4c78e15323f0
-- title:
--   Teich Lift: converges At of norm coeff B le
-- statement:
--   The Teich Lift construction uses the converges At of norm coeff B le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/ExtRobbaDMForward.lean#L51-L64
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/ExtRobbaDMForward.lean#L51-L64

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
  [CharP L p] [PerfectRing L p] {Γ : Type*} [CommRing Γ] (T : TeichLift p L Γ)

theorem GroundTheory.PAdicHodge.TeichLift.convergesAt_of_norm_coeffB_le {b : T.B} {θ : ℝ} (hθ : 0 ≤ θ)
    (h : ∀ n, ‖T.coeffB b n‖ ≤ θ) {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    ConvergesAt (T.coeffB b) ρ := by sorry
