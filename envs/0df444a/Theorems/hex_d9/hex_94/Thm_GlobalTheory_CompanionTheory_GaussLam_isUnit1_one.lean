-- Prove2me | Theorems.hex_d9.hex_94.Thm_GlobalTheory_CompanionTheory_GaussLam_isUnit1_one
-- name    : GlobalTheory.CompanionTheory.GaussLam.isUnit1_one
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T18:00:24.109215+00:00
-- url     : https://prove2.me/theorems/d994813d-d584-53f9-82f2-200ce387bc88
-- title:
--   Gauss Lam: is Unit1 one
-- statement:
--   The Gauss Lam construction uses the is Unit1 one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/WeilGaussConstantHypothesis.lean#L92-L93
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/WeilGaussConstantHypothesis.lean#L92-L93

import Mathlib
import Definitions.hex_44.hex_6c.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_LocalWhittakerDuality_WSteps
import Definitions.hex_66.hex_80.Def_GroundTheory_LocalFields_QuadraticAbelian_WeilRepQuadratic
import Definitions.hex_59.hex_50.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GTil
import Definitions.hex_77.hex_4a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WeilModulusHypothesis
import Definitions.hex_90.hex_6e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsHaarMeasureComapSubtype
import Definitions.hex_b5.hex_59.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_QuadraticExtensionTestVectorBound
import Definitions.hex_f5.hex_96.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsSchwartzZetaSeparatingCharacterStatement
import Definitions.hex_eb.hex_3d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_QuadraticCharacterNormGroupStatement
import Definitions.hex_bb.hex_ea.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WeilConstantQuadraticCharacterStatement
import Definitions.hex_a2.hex_86.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NormGroupIndexTwoStatement
import Definitions.hex_b6.hex_60.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SchwartzNormFormPullbackStatement
import Definitions.hex_2e.hex_aa.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousAlgebraNormStatement
import Definitions.hex_69.hex_d7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WeilGaussConstantSquareStatement
import Definitions.hex_1f.hex_62.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WeilGaussConstantNormOneStatement
import Definitions.hex_f0.hex_cf.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousEqOfSchwartzPairingStatement
import Definitions.hex_d8.hex_92.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WeilGaussConstantHypothesis
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix GroundTheory.LocalField GroundTheory.Automorphic Ad3 Ad3.K.GL2LocalData
open scoped ValuativeRel NNReal ENNReal
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GaussLam

theorem GlobalTheory.CompanionTheory.GaussLam.isUnit1_one {K : Type} [Field K] [TopologicalSpace K] : IsUnit1 (1 : Kˣ →* ℂˣ) := by sorry
