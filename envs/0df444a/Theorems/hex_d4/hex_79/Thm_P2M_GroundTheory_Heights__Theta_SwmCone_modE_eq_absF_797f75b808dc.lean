-- Prove2me | Theorems.hex_d4.hex_79.Thm_P2M_GroundTheory_Heights__Theta_SwmCone_modE_eq_absF_797f75b808dc
-- name    : P2M_GroundTheory_Heights__Theta_SwmCone_modE_eq_absF_797f75b808dc
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T15:21:03.534299+00:00
-- url     : https://prove2.me/theorems/d479f029-7de3-50b6-bd8b-909f461374bf
-- title:
--   P2 M Ground Theory Heights  Theta Swm Cone mod E eq abs F 797f75b808dc: P2 M Ground Theory Heights  Theta Swm Cone mod E eq abs F 797f75b808dc
-- statement:
--   The P2 M Ground Theory Heights  Theta Swm Cone mod E eq abs F 797f75b808dc construction uses the P2 M Ground Theory Heights  Theta Swm Cone mod E eq abs F 797f75b808dc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Theta/EisensteinZeta/AdicFrames/SwmConeHaar.lean#L102-L108
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Theta/EisensteinZeta/AdicFrames/SwmConeHaar.lean#L102-L108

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
variable {F : Type*} [Field F] [TopologicalSpace F] [IsTopologicalRing F] [LocallyCompactSpace F]
variable {K E : Type*} [Field K] [Field E] [Algebra K E] [Algebra.IsQuadraticExtension K E]
variable [Algebra K F]

theorem P2M_GroundTheory_Heights__Theta_SwmCone_modE_eq_absF_797f75b808dc (z : (F ⊗[K] E)ˣ) :
    modE F z = IndefiniteRowSideFullHecke.WmSys.absF (Algebra.norm F (z : F ⊗[K] E)) := by sorry

alias «GroundTheory».«Heights₂».«Theta».«SwmCone».«modE_eq_absF» := P2M_GroundTheory_Heights__Theta_SwmCone_modE_eq_absF_797f75b808dc
