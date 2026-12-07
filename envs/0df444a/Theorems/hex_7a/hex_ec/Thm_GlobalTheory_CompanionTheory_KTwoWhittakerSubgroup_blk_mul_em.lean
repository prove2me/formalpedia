-- Prove2me | Theorems.hex_7a.hex_ec.Thm_GlobalTheory_CompanionTheory_KTwoWhittakerSubgroup_blk_mul_em
-- name    : GlobalTheory.CompanionTheory.KTwoWhittakerSubgroup.blk_mul_em
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T14:31:38.061393+00:00
-- url     : https://prove2.me/theorems/7aec89ae-f444-58da-ac5b-7e94f67b8303
-- title:
--   KTwo Whittaker Subgroup: blk mul em
-- statement:
--   The KTwo Whittaker Subgroup construction uses the blk mul em property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/DetThreePointsEqExpansion.lean#L32-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/DetThreePointsEqExpansion.lean#L32-L36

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

theorem GlobalTheory.CompanionTheory.KTwoWhittakerSubgroup.blk_mul_em (h : GL (Fin 2) F) (x : Fin 2 → F) :
    LFS.blk x * (Ad3.K.GL2LocalData.em h).val = cat3 h.val x := by sorry
