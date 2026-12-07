-- Prove2me | Theorems.hex_a4.hex_dd.Thm_GlobalTheory_CompanionTheory_WGaussEx_wGaussEx
-- name    : GlobalTheory.CompanionTheory.WGaussEx.wGaussEx
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T19:19:02.405723+00:00
-- url     : https://prove2.me/theorems/a4ddc7d3-aea2-5d90-ab32-a88a74727b09
-- title:
--   WGauss Ex: w Gauss Ex
-- statement:
--   The WGauss Ex construction uses the w Gauss Ex property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/WeilGaussSumExistenceHypothesis.lean#L19-L63
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/WeilGaussSumExistenceHypothesis.lean#L19-L63

import Mathlib
import Definitions.hex_44.hex_6c.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_LocalWhittakerDuality_WSteps
import Definitions.hex_66.hex_80.Def_GroundTheory_LocalFields_QuadraticAbelian_WeilRepQuadratic
import Definitions.hex_c3.hex_a6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NormFormIntegralFourierFactorizationStatement
import Definitions.hex_0a.hex_b6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NormFormBallIntegralStabilizesStatement
import Definitions.hex_a4.hex_21.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NormFormBallIntegralScalingStatement
import Definitions.hex_f1.hex_eb.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NonNormBallIntegralVanishesStatement
import Definitions.hex_e1.hex_65.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NonNormGaussIntegralSignStatement
import Definitions.hex_07.hex_c6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NonNormWeilConstantValueStatement
import Definitions.hex_63.hex_be.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WeilGaussSumExistenceHypothesis
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix GroundTheory.LocalField GroundTheory.Automorphic Ad3 Ad3.K.GL2LocalData
open GroundTheory.LocalField.FiltrationCocycleLiftCriterion.WeilRep
open scoped ValuativeRel
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.WGaussEx

theorem GlobalTheory.CompanionTheory.WGaussEx.wGaussEx : Ad3.K.GL2LocalData.WGaussEx := by sorry
