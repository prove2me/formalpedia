-- Prove2me | Theorems.hex_6c.hex_d8.Thm_P2M_GroundTheory_Heights__Theta_IsoFrames_Chart_isOpen_isUnit_det_55afaf6b0a44
-- name    : P2M_GroundTheory_Heights__Theta_IsoFrames_Chart_isOpen_isUnit_det_55afaf6b0a44
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T14:10:08.703836+00:00
-- url     : https://prove2.me/theorems/6cd800a8-aeb0-53c4-8634-32ea3bc739b6
-- title:
--   P2 M Ground Theory Heights  Theta Iso Frames Chart is Open is Unit det 55afaf6b0a44: P2 M Ground Theory Heights  Theta Iso Frames Chart is Open is Unit det 55afaf6b0a44
-- statement:
--   The P2 M Ground Theory Heights  Theta Iso Frames Chart is Open is Unit det 55afaf6b0a44 construction uses the P2 M Ground Theory Heights  Theta Iso Frames Chart is Open is Unit det 55afaf6b0a44 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Theta/EisensteinZeta/AdicFrames/InstSecondCountableTopologyFrameSp.lean#L106-L108
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Theta/EisensteinZeta/AdicFrames/InstSecondCountableTopologyFrameSp.lean#L106-L108

import Mathlib
import Definitions.hex_b5.hex_d8.Def_GroundTheory_AutomorphicForms_AdelicUnitaryGroups_Topology
import Definitions.hex_7d.hex_0a.Def_GroundTheory_HeightsAndTheta_Theta_EisensteinZeta_AdicFrames_IsHermitianForExH
import Definitions.hex_2e.hex_0f.Def_GroundTheory_HeightsAndTheta_Theta_EisensteinZeta_AdicFrames_InstSecondCountableTopologyFrameSp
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
open Matrix TensorProduct GroundTheory.Automorphic Topology
noncomputable section
variable {K E : Type*} [Field K] [Field E] [Algebra K E] [Algebra.IsQuadraticExtension K E]
variable {R : Type*} [CommRing R] [Algebra K R] [TopologicalSpace R] [IsTopologicalRing R]
attribute [local instance] scTop finite_of_isQuadraticExtension isModuleTopology_tensor
  isTopologicalRing_tensor
variable (hRu : IsOpen {r : R | IsUnit r}) (hRi : ∀ r : R, IsUnit r → ContinuousAt Ring.inverse r)
include hRu

theorem P2M_GroundTheory_Heights__Theta_IsoFrames_Chart_isOpen_isUnit_det_55afaf6b0a44 {n : Type*} [Fintype n] [DecidableEq n] :
    IsOpen {M : Matrix n n (R ⊗[K] E) | IsUnit M.det} := by sorry

alias «GroundTheory».«Heights₂».«Theta».«IsoFrames».«Chart».«isOpen_isUnit_det» := P2M_GroundTheory_Heights__Theta_IsoFrames_Chart_isOpen_isUnit_det_55afaf6b0a44
