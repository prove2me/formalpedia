-- Prove2me | Theorems.hex_82.hex_5d.Thm_P2M_GroundTheory_Heights__Heights_CP_chernForm_eq_fsHerm_cfd2d92688fa
-- name    : P2M_GroundTheory_Heights__Heights_CP_chernForm_eq_fsHerm_cfd2d92688fa
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T13:40:49.039333+00:00
-- url     : https://prove2.me/theorems/825dc618-095f-55c9-ad94-3551f551cb3f
-- title:
--   P2 M Ground Theory Heights  Heights CP chern Form eq fs Herm cfd2d92688fa: P2 M Ground Theory Heights  Heights CP chern Form eq fs Herm cfd2d92688fa
-- statement:
--   The P2 M Ground Theory Heights  Heights CP chern Form eq fs Herm cfd2d92688fa construction uses the P2 M Ground Theory Heights  Heights CP chern Form eq fs Herm cfd2d92688fa property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/FubiniStudyTransition.lean#L79-L102
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/FubiniStudyTransition.lean#L79-L102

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

theorem P2M_GroundTheory_Heights__Heights_CP_chernForm_eq_fsHerm_cfd2d92688fa (i : Fin (N + 1)) (z ξ η : Fin N → ℂ) :
    ∑ a, ∑ b, chernCoeff i z a b * ξ a * conj (η b) =
      fsHerm (chartVec i z) (liftVec i ξ) (liftVec i η) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«CP».«chernForm_eq_fsHerm» := P2M_GroundTheory_Heights__Heights_CP_chernForm_eq_fsHerm_cfd2d92688fa
