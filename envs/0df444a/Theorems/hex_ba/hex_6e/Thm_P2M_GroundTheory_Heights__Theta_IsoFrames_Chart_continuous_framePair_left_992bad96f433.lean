-- Prove2me | Theorems.hex_ba.hex_6e.Thm_P2M_GroundTheory_Heights__Theta_IsoFrames_Chart_continuous_framePair_left_992bad96f433
-- name    : P2M_GroundTheory_Heights__Theta_IsoFrames_Chart_continuous_framePair_left_992bad96f433
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T15:16:10.978548+00:00
-- url     : https://prove2.me/theorems/ba6e84c7-6602-53fa-897f-0c54f5b3b8fb
-- title:
--   P2 M Ground Theory Heights  Theta Iso Frames Chart continuous frame Pair left 992bad96f433: P2 M Ground Theory Heights  Theta Iso Frames Chart continuous frame Pair left 992bad96f433
-- statement:
--   The P2 M Ground Theory Heights  Theta Iso Frames Chart continuous frame Pair left 992bad96f433 construction uses the P2 M Ground Theory Heights  Theta Iso Frames Chart continuous frame Pair left 992bad96f433 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Theta/EisensteinZeta/AdicFrames/ContinuousFramePairLeft.lean#L45-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Theta/EisensteinZeta/AdicFrames/ContinuousFramePairLeft.lean#L45-L48

import Mathlib
import Definitions.hex_7b.hex_3f.Def_GroundTheory_HeightsAndTheta_Theta_EisensteinZeta_AdicFrames_Imports
import Definitions.hex_a7.hex_35.Def_GroundTheory_HeightsAndTheta_Theta_EisensteinZeta_AdicFrames_ContinuousOnChartProjM
import Definitions.hex_66.hex_f3.Def_GroundTheory_HeightsAndTheta_Theta_EisensteinZeta_AdicFrames_FramePairAddRight
import Definitions.hex_2e.hex_0f.Def_GroundTheory_HeightsAndTheta_Theta_EisensteinZeta_AdicFrames_InstSecondCountableTopologyFrameSp
import Definitions.hex_b4.hex_e1.Def_GroundTheory_HeightsAndTheta_Theta_EisensteinZeta_AdicFrames_ContinuousFramePairLeft
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option linter.unusedSectionVars false
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Theta
open GroundTheory.Heights₂.Theta.IsoFrames
open GroundTheory.Heights₂.Theta.IsoFrames.Chart
open MeasureTheory Topology Filter Set Matrix TensorProduct GroundTheory.Automorphic FibreMeasure
noncomputable section
variable {K E : Type*} [Field K] [Field E] [Algebra K E] [Algebra.IsQuadraticExtension K E]
variable {R : Type*} [CommRing R] [Algebra K R] [TopologicalSpace R] [IsTopologicalRing R]
  [LocallyCompactSpace R] [T2Space R] [SecondCountableTopology R]
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {p : ℕ} {H : Matrix ι ι E}
attribute [local instance] scTop finite_of_isQuadraticExtension isModuleTopology_tensor
  isTopologicalRing_tensor
local infixl:70 " ⬝ " => @HMul.hMul _ _ _ instHMulOfFintypeOfMulOfAddCommMonoid

theorem P2M_GroundTheory_Heights__Theta_IsoFrames_Chart_continuous_framePair_left_992bad96f433 {q : ℕ} (Z : Matrix ι (Fin q) (R ⊗[K] E)) :
    Continuous (fun X : FrameSp K E R ι p ↦ framePair K E R H Z (toM X)) := by sorry

alias «GroundTheory».«Heights₂».«Theta».«IsoFrames».«Chart».«continuous_framePair_left» := P2M_GroundTheory_Heights__Theta_IsoFrames_Chart_continuous_framePair_left_992bad96f433
