-- Prove2me | Theorems.hex_c7.hex_a0.Thm_P2M_GroundTheory_Heights__Theta_IsoFrames_Chart_continuous_hermSpMat_efbca42759df
-- name    : P2M_GroundTheory_Heights__Theta_IsoFrames_Chart_continuous_hermSpMat_efbca42759df
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T14:10:08.697203+00:00
-- url     : https://prove2.me/theorems/c7a0839b-7749-5d43-be94-528b9916430e
-- title:
--   P2 M Ground Theory Heights  Theta Iso Frames Chart continuous herm Sp Mat efbca42759df: P2 M Ground Theory Heights  Theta Iso Frames Chart continuous herm Sp Mat efbca42759df
-- statement:
--   The P2 M Ground Theory Heights  Theta Iso Frames Chart continuous herm Sp Mat efbca42759df construction uses the P2 M Ground Theory Heights  Theta Iso Frames Chart continuous herm Sp Mat efbca42759df property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Theta/EisensteinZeta/AdicFrames/InstSecondCountableTopologyFrameSp.lean#L161-L162
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Theta/EisensteinZeta/AdicFrames/InstSecondCountableTopologyFrameSp.lean#L161-L162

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
variable [LocallyCompactSpace R] [T2Space R] [SecondCountableTopology R]
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {p : ℕ}

theorem P2M_GroundTheory_Heights__Theta_IsoFrames_Chart_continuous_hermSpMat_efbca42759df : Continuous (fun S : HermSp K E R p ↦ S.mat) := by sorry

alias «GroundTheory».«Heights₂».«Theta».«IsoFrames».«Chart».«continuous_hermSpMat» := P2M_GroundTheory_Heights__Theta_IsoFrames_Chart_continuous_hermSpMat_efbca42759df
