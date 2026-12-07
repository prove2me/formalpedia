-- Prove2me | Theorems.hex_aa.hex_b4.Thm_P2M_GlobalTheory_CompanionTheory_LocalWhittakerNorm_isUnit1_localChar__0247dacec005
-- name    : P2M_GlobalTheory_CompanionTheory_LocalWhittakerNorm_isUnit1_localChar__0247dacec005
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T20:45:23.453886+00:00
-- url     : https://prove2.me/theorems/aab4843b-6424-5f71-bf52-f93638162df8
-- title:
--   P2 M Global Theory Companion Theory Local Whittaker Norm is Unit1 local Char  0247dacec005: P2 M Global Theory Companion Theory Local Whittaker Norm is Unit1 local Char  0247dacec005
-- statement:
--   The P2 M Global Theory Companion Theory Local Whittaker Norm is Unit1 local Char  0247dacec005 construction uses the P2 M Global Theory Companion Theory Local Whittaker Norm is Unit1 local Char  0247dacec005 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/NormWhittakerIwasawaInvariance.lean#L22-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/NormWhittakerIwasawaInvariance.lean#L22-L24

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

theorem P2M_GlobalTheory_CompanionTheory_LocalWhittakerNorm_isUnit1_localChar__0247dacec005 (c : HeckeCharacter K) (w : PlK K) : IsUnit1 (localChar c w) := by sorry

alias «GlobalTheory».«CompanionTheory».«LocalWhittakerNorm».«isUnit1_localChar'» := P2M_GlobalTheory_CompanionTheory_LocalWhittakerNorm_isUnit1_localChar__0247dacec005
