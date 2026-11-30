-- Prove2me | Theorems.hex_81.hex_86.Thm_P2M_GroundTheory_Heights__Heights_CP_fsNormPoly_le_a24939f62a36
-- name    : P2M_GroundTheory_Heights__Heights_CP_fsNormPoly_le_a24939f62a36
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T04:14:57.660646+00:00
-- url     : https://prove2.me/theorems/8186e3cf-ba56-5242-9ff4-a836013649f7
-- title:
--   P2 M Ground Theory Heights  Heights CP fs Norm Poly le a24939f62a36: P2 M Ground Theory Heights  Heights CP fs Norm Poly le a24939f62a36
-- statement:
--   The P2 M Ground Theory Heights  Heights CP fs Norm Poly le a24939f62a36 construction uses the P2 M Ground Theory Heights  Heights CP fs Norm Poly le a24939f62a36 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/FubiniStudy.lean#L136-L151
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/FubiniStudy.lean#L136-L151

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

theorem P2M_GroundTheory_Heights__Heights_CP_fsNormPoly_le_a24939f62a36 {n : ℕ} {P : MvPolynomial (Fin (N + 1)) ℂ} (hP : P.IsHomogeneous n)
    (x : CP N) : fsNormPoly n P x ≤ ∑ d ∈ P.support, ‖P.coeff d‖ := by sorry

alias «GroundTheory».«Heights₂».«Heights».«CP».«fsNormPoly_le» := P2M_GroundTheory_Heights__Heights_CP_fsNormPoly_le_a24939f62a36
