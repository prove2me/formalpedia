-- Prove2me | Theorems.hex_5f.hex_7b.Thm_P2M_GroundTheory_Heights__Theta_IsoFrames_Chart_continuousOn_shiftT_0ce4c87ea98c
-- name    : P2M_GroundTheory_Heights__Theta_IsoFrames_Chart_continuousOn_shiftT_0ce4c87ea98c
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T15:16:10.936495+00:00
-- url     : https://prove2.me/theorems/5f7b664e-da20-5be7-bb99-38b67c88312a
-- title:
--   P2 M Ground Theory Heights  Theta Iso Frames Chart continuous On shift T 0ce4c87ea98c: P2 M Ground Theory Heights  Theta Iso Frames Chart continuous On shift T 0ce4c87ea98c
-- statement:
--   The P2 M Ground Theory Heights  Theta Iso Frames Chart continuous On shift T 0ce4c87ea98c construction uses the P2 M Ground Theory Heights  Theta Iso Frames Chart continuous On shift T 0ce4c87ea98c property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Theta/EisensteinZeta/AdicFrames/ContinuousFramePairLeft.lean#L146-L158
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Theta/EisensteinZeta/AdicFrames/ContinuousFramePairLeft.lean#L146-L158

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
variable (hRu : IsOpen {r : R | IsUnit r}) (hRi : ∀ r : R, IsUnit r → ContinuousAt Ring.inverse r)
include hRu hRi

theorem P2M_GroundTheory_Heights__Theta_IsoFrames_Chart_continuousOn_shiftT_0ce4c87ea98c (S : HermSp K E R p) :
    ContinuousOn (fun X : FrameSp K E R ι p ↦
      (ofM (shiftT (H := H) Z (toM X) S.mat) : FrameSp K E R (Fin p) p)) (chartSet R p H Z) := by sorry

alias «GroundTheory».«Heights₂».«Theta».«IsoFrames».«Chart».«continuousOn_shiftT» := P2M_GroundTheory_Heights__Theta_IsoFrames_Chart_continuousOn_shiftT_0ce4c87ea98c
