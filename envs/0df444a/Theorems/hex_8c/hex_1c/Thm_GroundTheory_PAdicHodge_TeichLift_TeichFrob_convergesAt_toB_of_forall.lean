-- Prove2me | Theorems.hex_8c.hex_1c.Thm_GroundTheory_PAdicHodge_TeichLift_TeichFrob_convergesAt_toB_of_forall
-- name    : GroundTheory.PAdicHodge.TeichLift.TeichFrob.convergesAt_toB_of_forall
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T13:23:41.236808+00:00
-- url     : https://prove2.me/theorems/8c1c152a-9455-4203-8ca6-232a45f85292
-- title:
--   Teich Frob: converges At to B of forall
-- statement:
--   The Teich Frob construction uses the converges At to B of forall property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/ExtRobbaDMForward.lean#L126-L131
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/ExtRobbaDMForward.lean#L126-L131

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

theorem GroundTheory.PAdicHodge.TeichLift.TeichFrob.convergesAt_toB_of_forall {z : T.B}
    (hz : ∀ ρ : ℝ, 0 < ρ → ρ < 1 → ConvergesAt (T.coeffB z) ρ) :
    ∀ ρ : ℝ, 0 < ρ → ρ < 1 → ConvergesAt (T.coeffB (F.toB z)) ρ := by sorry
