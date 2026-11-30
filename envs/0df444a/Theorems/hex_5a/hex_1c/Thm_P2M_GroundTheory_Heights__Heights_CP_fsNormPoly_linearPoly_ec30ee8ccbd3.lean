-- Prove2me | Theorems.hex_5a.hex_1c.Thm_P2M_GroundTheory_Heights__Heights_CP_fsNormPoly_linearPoly_ec30ee8ccbd3
-- name    : P2M_GroundTheory_Heights__Heights_CP_fsNormPoly_linearPoly_ec30ee8ccbd3
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T08:20:59.750896+00:00
-- url     : https://prove2.me/theorems/5a1c9419-4cec-4765-b1b3-8302ff5482a3
-- title:
--   P2 M Ground Theory Heights  Heights CP fs Norm Poly linear Poly ec30ee8ccbd3: P2 M Ground Theory Heights  Heights CP fs Norm Poly linear Poly ec30ee8ccbd3
-- statement:
--   The P2 M Ground Theory Heights  Heights CP fs Norm Poly linear Poly ec30ee8ccbd3 construction uses the P2 M Ground Theory Heights  Heights CP fs Norm Poly linear Poly ec30ee8ccbd3 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/FubiniStudy.lean#L111-L116
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/FubiniStudy.lean#L111-L116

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

theorem P2M_GroundTheory_Heights__Heights_CP_fsNormPoly_linearPoly_ec30ee8ccbd3 (ℓ : (Fin (N + 1) → ℂ) →ₗ[ℂ] ℂ) (x : CP N) :
    fsNormPoly 1 (linearPoly ℓ) x = fsNorm x (restrictForm ℓ x) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«CP».«fsNormPoly_linearPoly» := P2M_GroundTheory_Heights__Heights_CP_fsNormPoly_linearPoly_ec30ee8ccbd3
