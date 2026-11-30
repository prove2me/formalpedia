-- Prove2me | Theorems.hex_d0.hex_a0.Thm_GroundTheory_PAdicHodge_TeichLift_TeichFrob_twistFrob_res_untwist
-- name    : GroundTheory.PAdicHodge.TeichLift.TeichFrob.twistFrob_res_untwist
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T19:32:36.435996+00:00
-- url     : https://prove2.me/theorems/d0a05ce8-5113-5a9e-81b6-a69895f0df36
-- title:
--   Teich Frob: twist Frob res untwist
-- statement:
--   The Teich Frob construction uses the twist Frob res untwist property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/ExtRobbaEigenStep.lean#L126-L145
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/ExtRobbaEigenStep.lean#L126-L145

import Mathlib
import Definitions.hex_ac.hex_9c.Def_GroundTheory_PAdicHodge_ExtRobbaEigenGlue
import Definitions.hex_c0.hex_3d.Def_GroundTheory_PAdicHodge_ExtRobbaEigenStep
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
open Laurent Filter Topology UniformSpace
open GroundTheory.PAdicHodge.TeichLift
variable {p : ℕ} [hp : Fact p.Prime] {L : Type*} [NontriviallyNormedField L] [IsUltrametricDist L]
  [CharP L p] [PerfectRing L p] {Γ : Type*} [CommRing Γ] {T : TeichLift p L Γ}
open GroundTheory.PAdicHodge.TeichLift.TeichFrob
variable (F : T.TeichFrob) {n : ℕ}
variable {F}
variable {ρ : Set.Ioo (0 : ℝ) 1} (A : Matrix (Fin n) (Fin n) (T.RobbaExt ρ)) (N : ℕ)

theorem GroundTheory.PAdicHodge.TeichLift.TeichFrob.twistFrob_res_untwist (A' : Matrix (Fin n) (Fin n) (T.RobbaExt ρ)) (hAA : A * A' = 1)
    (w : Fin n → T.RobbaExt ρ) :
    F.twistFrob A N ρ (F.powRadius_le_self ρ)
        (fun i => T.res (F.le_rootRadius ρ) (F.untwist A' N w i)) =
      fun i => T.res (F.powRadius_le_self ρ) (w i) := by sorry
