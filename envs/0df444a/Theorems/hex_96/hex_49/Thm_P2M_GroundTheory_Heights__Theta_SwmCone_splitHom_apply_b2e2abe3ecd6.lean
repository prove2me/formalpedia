-- Prove2me | Theorems.hex_96.hex_49.Thm_P2M_GroundTheory_Heights__Theta_SwmCone_splitHom_apply_b2e2abe3ecd6
-- name    : P2M_GroundTheory_Heights__Theta_SwmCone_splitHom_apply_b2e2abe3ecd6
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T15:22:43.364771+00:00
-- url     : https://prove2.me/theorems/9649a7c7-ff97-54b0-b623-a1183f53eda3
-- title:
--   P2 M Ground Theory Heights  Theta Swm Cone split Hom apply b2e2abe3ecd6: P2 M Ground Theory Heights  Theta Swm Cone split Hom apply b2e2abe3ecd6
-- statement:
--   The P2 M Ground Theory Heights  Theta Swm Cone split Hom apply b2e2abe3ecd6 construction uses the P2 M Ground Theory Heights  Theta Swm Cone split Hom apply b2e2abe3ecd6 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Theta/EisensteinZeta/AdicFrames/SwmConeHaar.lean#L653-L654
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Theta/EisensteinZeta/AdicFrames/SwmConeHaar.lean#L653-L654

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
variable {K E : Type*} [Field K] [CharZero K] [Field E] [Algebra K E]
  [Algebra.IsQuadraticExtension K E]
variable {R : Type*} [Field R] [Algebra K R] [TopologicalSpace R] [IsTopologicalRing R]
variable {n : ℕ}

theorem P2M_GroundTheory_Heights__Theta_SwmCone_splitHom_apply_b2e2abe3ecd6 (p : HermSp K E R n × HermSp K E R n) :
    Chart.toM (splitHom K E R n p) = p.1.mat + (epsU K E R : R ⊗[K] E) • p.2.mat := by sorry

alias «GroundTheory».«Heights₂».«Theta».«SwmCone».«splitHom_apply» := P2M_GroundTheory_Heights__Theta_SwmCone_splitHom_apply_b2e2abe3ecd6
