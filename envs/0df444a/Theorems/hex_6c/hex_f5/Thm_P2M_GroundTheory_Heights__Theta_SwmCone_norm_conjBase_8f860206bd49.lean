-- Prove2me | Theorems.hex_6c.hex_f5.Thm_P2M_GroundTheory_Heights__Theta_SwmCone_norm_conjBase_8f860206bd49
-- name    : P2M_GroundTheory_Heights__Theta_SwmCone_norm_conjBase_8f860206bd49
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T15:20:36.144469+00:00
-- url     : https://prove2.me/theorems/6cf5898d-0a33-5bda-a911-f4b5decee11f
-- title:
--   P2 M Ground Theory Heights  Theta Swm Cone norm conj Base 8f860206bd49: P2 M Ground Theory Heights  Theta Swm Cone norm conj Base 8f860206bd49
-- statement:
--   The P2 M Ground Theory Heights  Theta Swm Cone norm conj Base 8f860206bd49 construction uses the P2 M Ground Theory Heights  Theta Swm Cone norm conj Base 8f860206bd49 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Theta/EisensteinZeta/AdicFrames/SwmConeHaar.lean#L316-L318
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Theta/EisensteinZeta/AdicFrames/SwmConeHaar.lean#L316-L318

import Mathlib
import Definitions.hex_39.hex_39.Def_GroundTheory_HeightsAndTheta_Theta_EisensteinZeta_AdicFrames_SwmConeStatements
import Definitions.hex_2e.hex_0f.Def_GroundTheory_HeightsAndTheta_Theta_EisensteinZeta_AdicFrames_InstSecondCountableTopologyFrameSp
import Definitions.hex_66.hex_f3.Def_GroundTheory_HeightsAndTheta_Theta_EisensteinZeta_AdicFrames_FramePairAddRight
import Definitions.hex_b4.hex_e1.Def_GroundTheory_HeightsAndTheta_Theta_EisensteinZeta_AdicFrames_ContinuousFramePairLeft
import Definitions.hex_b2.hex_c4.Def_GroundTheory_HeightsAndTheta_Theta_SchroedingerTranslates_WmSysEquivDet
import Definitions.hex_9b.hex_6c.Def_GroundTheory_HeightsAndTheta_Theta_LocallyCompactField_Countability
import Definitions.hex_15.hex_60.Def_GroundTheory_HeightsAndTheta_Theta_EisensteinZeta_AdicFrames_SwmConeHaar
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Theta
open GroundTheory.Heights₂.Theta.SwmCone
open MeasureTheory Topology Filter Matrix TensorProduct GroundTheory.Automorphic IsoFrames
open scoped ENNReal NNReal
attribute [local instance] IsoFrames.scTop finite_of_isQuadraticExtension isModuleTopology_tensor
  isTopologicalRing_tensor
variable {K E : Type*} [Field K] [Field E] [Algebra K E] [Algebra.IsQuadraticExtension K E]
variable {R : Type*} [Field R] [Algebra K R]
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ}

theorem P2M_GroundTheory_Heights__Theta_SwmCone_norm_conjBase_8f860206bd49 (z : R ⊗[K] E) :
    Algebra.norm R (conjBase K E R z) = Algebra.norm R z := by sorry

alias «GroundTheory».«Heights₂».«Theta».«SwmCone».«norm_conjBase» := P2M_GroundTheory_Heights__Theta_SwmCone_norm_conjBase_8f860206bd49
