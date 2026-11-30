-- Prove2me | Theorems.hex_5d.hex_fa.Thm_P2M_GroundTheory_Heights__Heights_CP_exists_supNorm_eq_a47e2e6bdba0
-- name    : P2M_GroundTheory_Heights__Heights_CP_exists_supNorm_eq_a47e2e6bdba0
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T08:20:41.30945+00:00
-- url     : https://prove2.me/theorems/5dfa46d7-8271-51f5-bebc-e7a36ba65b97
-- title:
--   P2 M Ground Theory Heights  Heights CP exists sup Norm eq a47e2e6bdba0: P2 M Ground Theory Heights  Heights CP exists sup Norm eq a47e2e6bdba0
-- statement:
--   The P2 M Ground Theory Heights  Heights CP exists sup Norm eq a47e2e6bdba0 construction uses the P2 M Ground Theory Heights  Heights CP exists sup Norm eq a47e2e6bdba0 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/FubiniStudy.lean#L163-L167
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/FubiniStudy.lean#L163-L167

import Mathlib
import Definitions.hex_cb.hex_c4.Def_GroundTheory_HeightsAndTheta_Heights_FubiniStudyIntegral
import Definitions.hex_c4.hex_a1.Def_GroundTheory_HeightsAndTheta_Heights_FubiniStudyChern
import Definitions.hex_63.hex_9d.Def_GroundTheory_HeightsAndTheta_Heights_FubiniStudy
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open scoped LinearAlgebra.Projectivization ContDiff
open MeasureTheory Topology Set MvPolynomial
noncomputable section
variable {N : ℕ}
open GroundTheory.Heights₂.Heights.CP

theorem P2M_GroundTheory_Heights__Heights_CP_exists_supNorm_eq_a47e2e6bdba0 {n : ℕ} {P : MvPolynomial (Fin (N + 1)) ℂ} (hP : P.IsHomogeneous n) :
    ∃ x : CP N, fsNormPoly n P x = supNorm n P := by sorry

alias «GroundTheory».«Heights₂».«Heights».«CP».«exists_supNorm_eq» := P2M_GroundTheory_Heights__Heights_CP_exists_supNorm_eq_a47e2e6bdba0
