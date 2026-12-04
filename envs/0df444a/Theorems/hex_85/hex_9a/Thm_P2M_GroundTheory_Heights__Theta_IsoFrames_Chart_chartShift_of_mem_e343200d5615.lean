-- Prove2me | Theorems.hex_85.hex_9a.Thm_P2M_GroundTheory_Heights__Theta_IsoFrames_Chart_chartShift_of_mem_e343200d5615
-- name    : P2M_GroundTheory_Heights__Theta_IsoFrames_Chart_chartShift_of_mem_e343200d5615
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T15:16:18.526501+00:00
-- url     : https://prove2.me/theorems/859a5c97-c0c5-5eb3-8e57-070f7d2b6581
-- title:
--   P2 M Ground Theory Heights  Theta Iso Frames Chart chart Shift of mem e343200d5615: P2 M Ground Theory Heights  Theta Iso Frames Chart chart Shift of mem e343200d5615
-- statement:
--   The P2 M Ground Theory Heights  Theta Iso Frames Chart chart Shift of mem e343200d5615 construction uses the P2 M Ground Theory Heights  Theta Iso Frames Chart chart Shift of mem e343200d5615 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Theta/EisensteinZeta/AdicFrames/ContinuousFramePairLeft.lean#L79-L84
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Theta/EisensteinZeta/AdicFrames/ContinuousFramePairLeft.lean#L79-L84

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
variable {Z : Matrix ι (Fin p) (R ⊗[K] E)}

theorem P2M_GroundTheory_Heights__Theta_IsoFrames_Chart_chartShift_of_mem_e343200d5615 {S : HermSp K E R p} {X : FrameSp K E R ι p}
    (hX : X ∈ chartSet R p H Z) :
    toM (chartShift H Z S X) = shiftT (H := H) Z (toM X) S.mat := by sorry

alias «GroundTheory».«Heights₂».«Theta».«IsoFrames».«Chart».«chartShift_of_mem» := P2M_GroundTheory_Heights__Theta_IsoFrames_Chart_chartShift_of_mem_e343200d5615
