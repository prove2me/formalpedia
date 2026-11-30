-- Prove2me | Theorems.hex_4e.hex_54.Thm_P2M_GroundTheory_Heights__Heights_CP_supNorm_eq_zero_iff_a8162d9c83bb
-- name    : P2M_GroundTheory_Heights__Heights_CP_supNorm_eq_zero_iff_a8162d9c83bb
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T08:22:18.483255+00:00
-- url     : https://prove2.me/theorems/4e543383-6215-5d9e-b967-b73c7d1e59a8
-- title:
--   P2 M Ground Theory Heights  Heights CP sup Norm eq zero iff a8162d9c83bb: P2 M Ground Theory Heights  Heights CP sup Norm eq zero iff a8162d9c83bb
-- statement:
--   The P2 M Ground Theory Heights  Heights CP sup Norm eq zero iff a8162d9c83bb construction uses the P2 M Ground Theory Heights  Heights CP sup Norm eq zero iff a8162d9c83bb property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/FubiniStudy.lean#L188-L195
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/FubiniStudy.lean#L188-L195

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

theorem P2M_GroundTheory_Heights__Heights_CP_supNorm_eq_zero_iff_a8162d9c83bb {n : ℕ} {P : MvPolynomial (Fin (N + 1)) ℂ} (hP : P.IsHomogeneous n) :
    supNorm (N := N) n P = 0 ↔ P = 0 := by sorry

alias «GroundTheory».«Heights₂».«Heights».«CP».«supNorm_eq_zero_iff» := P2M_GroundTheory_Heights__Heights_CP_supNorm_eq_zero_iff_a8162d9c83bb
