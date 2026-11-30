-- Prove2me | Theorems.hex_a7.hex_52.Thm_P2M_GroundTheory_Heights__Heights_CP_bddAbove_fsNormPoly_04d7169abdb0
-- name    : P2M_GroundTheory_Heights__Heights_CP_bddAbove_fsNormPoly_04d7169abdb0
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T04:14:59.234309+00:00
-- url     : https://prove2.me/theorems/a752ad3f-ab20-5f87-bf72-4f1cdeb3cfd9
-- title:
--   P2 M Ground Theory Heights  Heights CP bdd Above fs Norm Poly 04d7169abdb0: P2 M Ground Theory Heights  Heights CP bdd Above fs Norm Poly 04d7169abdb0
-- statement:
--   The P2 M Ground Theory Heights  Heights CP bdd Above fs Norm Poly 04d7169abdb0 construction uses the P2 M Ground Theory Heights  Heights CP bdd Above fs Norm Poly 04d7169abdb0 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/FubiniStudy.lean#L155-L157
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/FubiniStudy.lean#L155-L157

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

theorem P2M_GroundTheory_Heights__Heights_CP_bddAbove_fsNormPoly_04d7169abdb0 {n : ℕ} {P : MvPolynomial (Fin (N + 1)) ℂ} (hP : P.IsHomogeneous n) :
    BddAbove (range (fsNormPoly (N := N) n P)) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«CP».«bddAbove_fsNormPoly» := P2M_GroundTheory_Heights__Heights_CP_bddAbove_fsNormPoly_04d7169abdb0
