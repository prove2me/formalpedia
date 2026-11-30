-- Prove2me | Theorems.hex_a2.hex_00.Thm_P2M_GroundTheory_Heights__Heights_Targets_NumberFieldBoxCount_relIndex_latticeImage_f7466f34a664
-- name    : P2M_GroundTheory_Heights__Heights_Targets_NumberFieldBoxCount_relIndex_latticeImage_f7466f34a664
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T12:17:24.982227+00:00
-- url     : https://prove2.me/theorems/a200f936-f2b5-5d93-b510-701a10642621
-- title:
--   P2 M Ground Theory Heights  Heights Targets Number Field Box Count rel Index lattice Image f7466f34a664: P2 M Ground Theory Heights  Heights Targets Number Field Box Count rel Index lattice Image f746
-- statement:
--   The P2 M Ground Theory Heights  Heights Targets Number Field Box Count rel Index lattice Image f7466f34a664 construction uses the P2 M Ground Theory Heights  Heights Targets Number Field Box Count rel Index lattice Image f7466f34a664 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/OrbitLimits/PNumberFieldBoxCount.lean#L61-L64
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/OrbitLimits/PNumberFieldBoxCount.lean#L61-L64

import Mathlib
import Definitions.hex_8c.hex_ea.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_StatementsNumberFieldBoxCount
import Definitions.hex_49.hex_a3.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_StatementsLatticeImageZLattice
import Definitions.hex_f5.hex_d2.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_StatementsCovolumeRelIndex
import Definitions.hex_5f.hex_bf.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_StatementsEmbeddingSumPlaces
import Definitions.hex_c2.hex_51.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_StatementsMixedBoxCount
import Definitions.hex_1a.hex_f6.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_PNumberFieldBoxCount
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Targets
open NumberField NumberField.InfinitePlace NumberField.mixedEmbedding MeasureTheory
open GroundTheory.Heights₂.Heights.Targets.NumberFieldBoxCount

theorem P2M_GroundTheory_Heights__Heights_Targets_NumberFieldBoxCount_relIndex_latticeImage_f7466f34a664 {F : Type*} [Field F] [NumberField F] (H K : AddSubgroup F) :
    (latticeImage F H).toAddSubgroup.relIndex (latticeImage F K).toAddSubgroup = H.relIndex K := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Targets».«NumberFieldBoxCount».«relIndex_latticeImage» := P2M_GroundTheory_Heights__Heights_Targets_NumberFieldBoxCount_relIndex_latticeImage_f7466f34a664
