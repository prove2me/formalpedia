-- Prove2me | Theorems.hex_52.hex_ec.Thm_P2M_GroundTheory_PAdicHodge_TeichLift_extNorm_pow__6e85dea79c82
-- name    : P2M_GroundTheory_PAdicHodge_TeichLift_extNorm_pow__6e85dea79c82
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T19:34:48.466177+00:00
-- url     : https://prove2.me/theorems/52ec4ba6-c890-55a3-8e83-bd9bdc8e98b5
-- title:
--   P2 M Ground Theory PAdic Hodge Teich Lift ext Norm pow  6e85dea79c82: P2 M Ground Theory PAdic Hodge Teich Lift ext Norm pow  6e85dea79c82
-- statement:
--   The P2 M Ground Theory PAdic Hodge Teich Lift ext Norm pow  6e85dea79c82 construction uses the P2 M Ground Theory PAdic Hodge Teich Lift ext Norm pow  6e85dea79c82 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/ExtRobbaEigenStep.lean#L54-L58
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/ExtRobbaEigenStep.lean#L54-L58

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

theorem P2M_GroundTheory_PAdicHodge_TeichLift_extNorm_pow__6e85dea79c82 {σ : Set.Ioo (0 : ℝ) 1} (ρ : Set.Ioc (0 : ℝ) σ) (x : T.RobbaExt σ) (k : ℕ) :
    T.extNorm σ ρ (x ^ k) = T.extNorm σ ρ x ^ k := by sorry

alias «GroundTheory».«PAdicHodge».«TeichLift».«extNorm_pow'» := P2M_GroundTheory_PAdicHodge_TeichLift_extNorm_pow__6e85dea79c82
