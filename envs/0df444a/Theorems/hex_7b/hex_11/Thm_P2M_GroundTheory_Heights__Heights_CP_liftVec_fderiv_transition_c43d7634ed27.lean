-- Prove2me | Theorems.hex_7b.hex_11.Thm_P2M_GroundTheory_Heights__Heights_CP_liftVec_fderiv_transition_c43d7634ed27
-- name    : P2M_GroundTheory_Heights__Heights_CP_liftVec_fderiv_transition_c43d7634ed27
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T13:42:23.310815+00:00
-- url     : https://prove2.me/theorems/7b11ad37-4af4-4951-9417-6a81bb7d3d20
-- title:
--   P2 M Ground Theory Heights  Heights CP lift Vec fderiv transition c43d7634ed27: P2 M Ground Theory Heights  Heights CP lift Vec fderiv transition c43d7634ed27
-- statement:
--   The P2 M Ground Theory Heights  Heights CP lift Vec fderiv transition c43d7634ed27 construction uses the P2 M Ground Theory Heights  Heights CP lift Vec fderiv transition c43d7634ed27 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/FubiniStudyTransition.lean#L150-L164
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/FubiniStudyTransition.lean#L150-L164

import Mathlib
import Definitions.hex_c4.hex_a1.Def_GroundTheory_HeightsAndTheta_Heights_FubiniStudyChern
import Definitions.hex_4d.hex_c3.Def_GroundTheory_HeightsAndTheta_Heights_FubiniStudyTransition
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
open scoped ComplexConjugate Matrix
open Set
noncomputable section
variable {N : ℕ}
open GroundTheory.Heights₂.Heights.CP

theorem P2M_GroundTheory_Heights__Heights_CP_liftVec_fderiv_transition_c43d7634ed27 (i j : Fin (N + 1)) {z : Fin N → ℂ} (hz : chartVec i z j ≠ 0)
    (ξ : Fin N → ℂ) :
    liftVec j (fderiv ℂ (transition i j) z ξ) = (chartVec i z j)⁻¹ •
      (liftVec i ξ + (-(liftVec i ξ j / chartVec i z j)) • chartVec i z) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«CP».«liftVec_fderiv_transition» := P2M_GroundTheory_Heights__Heights_CP_liftVec_fderiv_transition_c43d7634ed27
