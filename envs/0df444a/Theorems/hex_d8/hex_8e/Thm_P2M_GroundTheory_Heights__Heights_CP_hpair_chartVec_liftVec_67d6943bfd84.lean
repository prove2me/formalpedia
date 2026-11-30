-- Prove2me | Theorems.hex_d8.hex_8e.Thm_P2M_GroundTheory_Heights__Heights_CP_hpair_chartVec_liftVec_67d6943bfd84
-- name    : P2M_GroundTheory_Heights__Heights_CP_hpair_chartVec_liftVec_67d6943bfd84
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T13:41:13.800972+00:00
-- url     : https://prove2.me/theorems/d88ee82e-cd32-5bef-97af-231657e02807
-- title:
--   P2 M Ground Theory Heights  Heights CP hpair chart Vec lift Vec 67d6943bfd84: P2 M Ground Theory Heights  Heights CP hpair chart Vec lift Vec 67d6943bfd84
-- statement:
--   The P2 M Ground Theory Heights  Heights CP hpair chart Vec lift Vec 67d6943bfd84 construction uses the P2 M Ground Theory Heights  Heights CP hpair chart Vec lift Vec 67d6943bfd84 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/FubiniStudyTransition.lean#L70-L72
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/FubiniStudyTransition.lean#L70-L72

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

theorem P2M_GroundTheory_Heights__Heights_CP_hpair_chartVec_liftVec_67d6943bfd84 (i : Fin (N + 1)) (z η : Fin N → ℂ) :
    hpair (chartVec i z) (liftVec i η) = ∑ k, z k * conj (η k) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«CP».«hpair_chartVec_liftVec» := P2M_GroundTheory_Heights__Heights_CP_hpair_chartVec_liftVec_67d6943bfd84
