-- Prove2me | Theorems.hex_65.hex_74.Thm_P2M_GlobalTheory_CompanionTheory_LocalWhittakerNorm_isUnit1_cAt__5d3be086fc6e
-- name    : P2M_GlobalTheory_CompanionTheory_LocalWhittakerNorm_isUnit1_cAt__5d3be086fc6e
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T20:46:07.092279+00:00
-- url     : https://prove2.me/theorems/65747b9c-d0c6-5ac4-9d60-cfdf19eda4ef
-- title:
--   P2 M Global Theory Companion Theory Local Whittaker Norm is Unit1 c At  5d3be086fc6e: P2 M Global Theory Companion Theory Local Whittaker Norm is Unit1 c At  5d3be086fc6e
-- statement:
--   The P2 M Global Theory Companion Theory Local Whittaker Norm is Unit1 c At  5d3be086fc6e construction uses the P2 M Global Theory Companion Theory Local Whittaker Norm is Unit1 c At  5d3be086fc6e property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/NormWhittakerIwasawaInvariance.lean#L26-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/NormWhittakerIwasawaInvariance.lean#L26-L29

import Mathlib
import Definitions.hex_50.hex_6b.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_KFiniteThetaLifts_PureThetaTransfer_ConstantTermModerateGrowth
import Definitions.hex_ee.hex_78.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsAdelicNormVecMulLeMul
import Definitions.hex_47.hex_2b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FactorizationPureIntegrand
import Definitions.hex_e4.hex_01.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GlobalWhittakerUnipotentCharacter
import Definitions.hex_2f.hex_24.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WeilCentralCharacterHypothesis
import Definitions.hex_cd.hex_98.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SplitCentralCharacterHypothesis
import Definitions.hex_ea.hex_8d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NormWhittakerIwasawaInvariance
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic Ad3 Ad3.K Ad3.K.QuadraticBaseChangeGL3 Ad3.K.QuadraticBaseChangeGL3.Th
open GroundTheory.Automorphic.GodementSection (localChar)
open GroundTheory.Automorphic.Reduction (finAt infAt maxCompact)
open GroundTheory.Automorphic.GLnLocal (integralGL)
open Ad3.R (G2 Jd md KA LInv IsLoc2 pt pri dia2)
open GroundTheory.Global.AdicLiesOver
open scoped NumberField.AdeleRing ValuativeRel
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LocalWhittakerNorm
variable {K : Type} [Field K] [NumberField K]

theorem P2M_GlobalTheory_CompanionTheory_LocalWhittakerNorm_isUnit1_cAt__5d3be086fc6e (c : HeckeCharacter K) (v : Pl) (w : PlK K) [w.asIdeal.LiesOver v.asIdeal] :
    IsUnit1 (cAt c v w) := by sorry

alias «GlobalTheory».«CompanionTheory».«LocalWhittakerNorm».«isUnit1_cAt'» := P2M_GlobalTheory_CompanionTheory_LocalWhittakerNorm_isUnit1_cAt__5d3be086fc6e
