-- Prove2me | Theorems.hex_ad.hex_c4.Thm_GlobalTheory_CompanionTheory_KTwoWhittakerSubgroup_mp_det_em
-- name    : GlobalTheory.CompanionTheory.KTwoWhittakerSubgroup.mp_det_em
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T14:31:28.067317+00:00
-- url     : https://prove2.me/theorems/adc4b9d5-4336-58a3-b6b3-5cc6ac8e059a
-- title:
--   KTwo Whittaker Subgroup: mp det em
-- statement:
--   The KTwo Whittaker Subgroup construction uses the mp det em property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/DetThreePointsEqExpansion.lean#L57-L62
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/DetThreePointsEqExpansion.lean#L57-L62

import Mathlib
import Definitions.hex_8f.hex_d6.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_LocalWhittakerDuality_WhittakerFunctionalEquationAdditive
import Definitions.hex_d3.hex_b1.Def_GroundTheory_HeightsAndTheta_Theta_WeilNonarchProps
import Definitions.hex_95.hex_47.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DetThreePointsEqExpansion
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix GroundTheory.LocalField GroundTheory.Automorphic Ad3 Ad3.K.GL2LocalData
open scoped ValuativeRel
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.KTwoWhittakerSubgroup
open scoped NNReal
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [MeasurableSpace F] [BorelSpace F]

theorem GlobalTheory.CompanionTheory.KTwoWhittakerSubgroup.mp_det_em (h : GL (Fin 2) F) (s : ℂ) :
    mp (GeneralLinearGroup.det (Ad3.K.GL2LocalData.em h)) s = mp (GeneralLinearGroup.det h) s := by sorry
