-- Prove2me | Theorems.hex_a3.hex_ab.Thm_P2M_GroundTheory_Heights__Theta_WmSysEquiv_addEquivAddHaarChar_eq_absF_det_16728f0a45c5
-- name    : P2M_GroundTheory_Heights__Theta_WmSysEquiv_addEquivAddHaarChar_eq_absF_det_16728f0a45c5
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T20:46:23.692459+00:00
-- url     : https://prove2.me/theorems/a3abc680-3230-5f0b-845f-3bdba4b191fe
-- title:
--   P2 M Ground Theory Heights  Theta Wm Sys Equiv add Equiv Add Haar Char eq abs F det 16728f0a45c5: P2 M Ground Theory Heights  Theta Wm Sys Equiv add Equiv Add Haar Char eq abs F det 16728f0a45c5
-- statement:
--   The P2 M Ground Theory Heights  Theta Wm Sys Equiv add Equiv Add Haar Char eq abs F det 16728f0a45c5 construction uses the P2 M Ground Theory Heights  Theta Wm Sys Equiv add Equiv Add Haar Char eq abs F det 16728f0a45c5 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Theta/SchroedingerTranslates/WmSysEquivDet.lean#L261-L285
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Theta/SchroedingerTranslates/WmSysEquivDet.lean#L261-L285

import Mathlib
import Definitions.hex_f5.hex_37.Def_GroundTheory_HeightsAndTheta_Theta_EisensteinZeta_WeilPolarization_WmSysObjects
import Definitions.hex_99.hex_fa.Def_GroundTheory_HeightsAndTheta_Theta_SchroedingerTranslates_ExistsInverseFontaineElementMemFilNegOne
import Definitions.hex_9b.hex_6c.Def_GroundTheory_HeightsAndTheta_Theta_LocallyCompactField_Countability
import Definitions.hex_b2.hex_c4.Def_GroundTheory_HeightsAndTheta_Theta_SchroedingerTranslates_WmSysEquivDet
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Theta
open GroundTheory.Heights₂.Theta.WmSysEquiv
open MeasureTheory Measure Topology Filter Set
open scoped NNReal ENNReal Pointwise
set_option linter.unusedSectionVars false

theorem P2M_GroundTheory_Heights__Theta_WmSysEquiv_addEquivAddHaarChar_eq_absF_det_16728f0a45c5 {F : Type*} [Field F] [TopologicalSpace F]
    [IsTopologicalRing F] [LocallyCompactSpace F] [T2Space F] (hF : ¬ DiscreteTopology F)
    {X : Type*} [AddCommGroup X] [Module F X] [FiniteDimensional F X] [TopologicalSpace X]
    [IsModuleTopology F X] [MeasurableSpace X] [BorelSpace X] [IsTopologicalAddGroup X]
    [LocallyCompactSpace X] (L : X ≃ₗ[F] X) (H : X ≃ₜ+ X) (hH : ∀ x, H x = L x) :
    addEquivAddHaarChar H = IndefiniteRowSideFullHecke.WmSys.absF (LinearMap.det (L : X →ₗ[F] X)) := by sorry

alias «GroundTheory».«Heights₂».«Theta».«WmSysEquiv».«addEquivAddHaarChar_eq_absF_det» := P2M_GroundTheory_Heights__Theta_WmSysEquiv_addEquivAddHaarChar_eq_absF_det_16728f0a45c5
