-- Prove2me | Theorems.hex_62.hex_25.Thm_P2M_GroundTheory_Heights__Heights_CP_hasFDerivAt_transition_26c6519e9075
-- name    : P2M_GroundTheory_Heights__Heights_CP_hasFDerivAt_transition_26c6519e9075
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T08:46:20.134155+00:00
-- url     : https://prove2.me/theorems/6225668c-70ae-40ad-aef5-4ad12a00dbc1
-- title:
--   P2 M Ground Theory Heights  Heights CP has FDeriv At transition 26c6519e9075: P2 M Ground Theory Heights  Heights CP has FDeriv At transition 26c6519e9075
-- statement:
--   The P2 M Ground Theory Heights  Heights CP has FDeriv At transition 26c6519e9075 construction uses the P2 M Ground Theory Heights  Heights CP has FDeriv At transition 26c6519e9075 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/FubiniStudyTransition.lean#L133-L144
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/FubiniStudyTransition.lean#L133-L144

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

theorem P2M_GroundTheory_Heights__Heights_CP_hasFDerivAt_transition_26c6519e9075 (i j : Fin (N + 1)) {z : Fin N → ℂ} (hz : chartVec i z j ≠ 0) :
    HasFDerivAt (transition i j) (ContinuousLinearMap.pi fun k =>
      chartVec i z (j.succAbove k) • ((-(chartVec i z j ^ 2)⁻¹) •
          (ContinuousLinearMap.proj j).comp (liftCLM i)) +
        (chartVec i z j)⁻¹ • (ContinuousLinearMap.proj (j.succAbove k)).comp (liftCLM i)) z := by sorry

alias «GroundTheory».«Heights₂».«Heights».«CP».«hasFDerivAt_transition» := P2M_GroundTheory_Heights__Heights_CP_hasFDerivAt_transition_26c6519e9075
