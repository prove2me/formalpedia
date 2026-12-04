-- Prove2me | Theorems.hex_a6.hex_97.Thm_P2M_GroundTheory_Heights__Theta_SwmCone_not_discreteTopology_infinitePlace_a05455fac501
-- name    : P2M_GroundTheory_Heights__Theta_SwmCone_not_discreteTopology_infinitePlace_a05455fac501
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T15:21:55.154047+00:00
-- url     : https://prove2.me/theorems/a697a58d-304a-5e50-9f3b-2f2ad2cf22af
-- title:
--   P2 M Ground Theory Heights  Theta Swm Cone not discrete Topology infinite Place a05455fac501: P2 M Ground Theory Heights  Theta Swm Cone not discrete Topology infinite Place a05455fac501
-- statement:
--   The P2 M Ground Theory Heights  Theta Swm Cone not discrete Topology infinite Place a05455fac501 construction uses the P2 M Ground Theory Heights  Theta Swm Cone not discrete Topology infinite Place a05455fac501 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Theta/EisensteinZeta/AdicFrames/SwmConeHaar.lean#L780-L792
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Theta/EisensteinZeta/AdicFrames/SwmConeHaar.lean#L780-L792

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
open NumberField IsDedekindDomain
variable {K : Type*} [Field K] [NumberField K]

theorem P2M_GroundTheory_Heights__Theta_SwmCone_not_discreteTopology_infinitePlace_a05455fac501 (w : InfinitePlace K) : ¬ DiscreteTopology w.Completion := by sorry

alias «GroundTheory».«Heights₂».«Theta».«SwmCone».«not_discreteTopology_infinitePlace» := P2M_GroundTheory_Heights__Theta_SwmCone_not_discreteTopology_infinitePlace_a05455fac501
