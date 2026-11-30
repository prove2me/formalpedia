-- Prove2me | Theorems.hex_d6.hex_11.Thm_GroundTheory_PAdicHodge_TeichLift_TeichFrob_toB_fwdSum_sub
-- name    : GroundTheory.PAdicHodge.TeichLift.TeichFrob.toB_fwdSum_sub
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T13:33:54.057603+00:00
-- url     : https://prove2.me/theorems/d611e428-08cc-4c52-a61b-8fca2eb6e595
-- title:
--   Teich Frob: to B fwd Sum sub
-- statement:
--   The Teich Frob construction uses the to B fwd Sum sub property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/ExtRobbaDMForward.lean#L245-L254
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/ExtRobbaDMForward.lean#L245-L254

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
open GroundTheory.PAdicHodge.TeichLift.TeichFrob
variable {T} (F : T.TeichFrob)

theorem GroundTheory.PAdicHodge.TeichLift.TeichFrob.toB_fwdSum_sub (c : ℕ) (w : T.B) (K : ℕ) :
    F.toB (F.fwdSum c w K) - algebraMap Γ T.B T.π ^ c * F.fwdSum c w K =
      algebraMap Γ T.B T.π ^ c * w - algebraMap Γ T.B T.π ^ c * (F.fwd c)^[K] w := by sorry
