-- Prove2me | Theorems.hex_91.hex_e1.Thm_GlobalTheory_CompanionTheory_KTwoWhittakerSubgroup_inn_em
-- name    : GlobalTheory.CompanionTheory.KTwoWhittakerSubgroup.inn_em
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T14:30:30.644998+00:00
-- url     : https://prove2.me/theorems/91e13090-d856-5668-be59-7e8ebf79cd3d
-- title:
--   KTwo Whittaker Subgroup: inn em
-- statement:
--   The KTwo Whittaker Subgroup construction uses the inn em property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/DetThreePointsEqExpansion.lean#L64-L83
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/DetThreePointsEqExpansion.lean#L64-L83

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

theorem GlobalTheory.CompanionTheory.KTwoWhittakerSubgroup.inn_em (ψ : AddChar F Circle) (Φ : Matrix (Fin 2) (Fin 3) F → ℂ) (k h : GL (Fin 2) F) :
    LFS.inn ψ Φ k (Ad3.K.GL2LocalData.em h) =
      ((((modulus (k.val).det)⁻¹ : ℝ≥0) : ℝ) : ℂ) * pFT ψ Φ (k * h).val (e2r k⁻¹) := by sorry
