-- Prove2me | Theorems.hex_c5.hex_27.Thm_P2M_GroundTheory_Heights__Theta_SwmCone_not_discreteTopology_of_norm_lt_one_1d0bbac2efa5
-- name    : P2M_GroundTheory_Heights__Theta_SwmCone_not_discreteTopology_of_norm_lt_one_1d0bbac2efa5
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T15:21:51.675378+00:00
-- url     : https://prove2.me/theorems/c52767d9-e1f4-5700-8968-eb0808d507c0
-- title:
--   P2 M Ground Theory Heights  Theta Swm Cone not discrete Topology of norm lt one 1d0bbac2efa5: P2 M Ground Theory Heights  Theta Swm Cone not discrete Topology of norm lt one 1d0bbac2efa5
-- statement:
--   The P2 M Ground Theory Heights  Theta Swm Cone not discrete Topology of norm lt one 1d0bbac2efa5 construction uses the P2 M Ground Theory Heights  Theta Swm Cone not discrete Topology of norm lt one 1d0bbac2efa5 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Theta/EisensteinZeta/AdicFrames/SwmConeHaar.lean#L767-L776
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Theta/EisensteinZeta/AdicFrames/SwmConeHaar.lean#L767-L776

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

theorem P2M_GroundTheory_Heights__Theta_SwmCone_not_discreteTopology_of_norm_lt_one_1d0bbac2efa5 {F : Type*} [NormedField F] {x : F} (hx0 : x ≠ 0)
    (hx1 : ‖x‖ < 1) : ¬ DiscreteTopology F := by sorry

alias «GroundTheory».«Heights₂».«Theta».«SwmCone».«not_discreteTopology_of_norm_lt_one» := P2M_GroundTheory_Heights__Theta_SwmCone_not_discreteTopology_of_norm_lt_one_1d0bbac2efa5
