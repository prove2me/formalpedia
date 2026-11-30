-- Prove2me | Theorems.hex_bd.hex_99.Thm_P2M_GroundTheory_Heights__Heights_CP_fsNormPoly_mk_1175db4b37a3
-- name    : P2M_GroundTheory_Heights__Heights_CP_fsNormPoly_mk_1175db4b37a3
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T05:03:18.910412+00:00
-- url     : https://prove2.me/theorems/bd996311-68ac-4dfc-8e0b-f3c86d8c82ac
-- title:
--   P2 M Ground Theory Heights  Heights CP fs Norm Poly mk 1175db4b37a3: P2 M Ground Theory Heights  Heights CP fs Norm Poly mk 1175db4b37a3
-- statement:
--   The P2 M Ground Theory Heights  Heights CP fs Norm Poly mk 1175db4b37a3 construction uses the P2 M Ground Theory Heights  Heights CP fs Norm Poly mk 1175db4b37a3 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/FubiniStudy.lean#L82-L92
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/FubiniStudy.lean#L82-L92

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

theorem P2M_GroundTheory_Heights__Heights_CP_fsNormPoly_mk_1175db4b37a3 {n : ℕ} {P : MvPolynomial (Fin (N + 1)) ℂ} (hP : P.IsHomogeneous n)
    (v : Fin (N + 1) → ℂ) (hv : v ≠ 0) :
    fsNormPoly n P (Projectivization.mk ℂ v hv) = ‖eval v P‖ / norm2 v ^ n := by sorry

alias «GroundTheory».«Heights₂».«Heights».«CP».«fsNormPoly_mk» := P2M_GroundTheory_Heights__Heights_CP_fsNormPoly_mk_1175db4b37a3
