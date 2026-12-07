-- Prove2me | Theorems.hex_ab.hex_b2.Thm_GlobalTheory_CompanionTheory_IwasawaBound_md_mul
-- name    : GlobalTheory.CompanionTheory.IwasawaBound.md_mul
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T17:54:04.371384+00:00
-- url     : https://prove2.me/theorems/abb2b2e6-5396-5f46-ae7a-6c7a3b2596d7
-- title:
--   Iwasawa Bound: md mul
-- statement:
--   The Iwasawa Bound construction uses the md mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExistsAdelicNormVecMulLeMul.lean#L79-L80
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExistsAdelicNormVecMulLeMul.lean#L79-L80

import Mathlib
import Definitions.hex_16.hex_d7.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_KFiniteThetaLifts_PureThetaTransfer_TTRANS
import Definitions.hex_ba.hex_80.Def_GroundTheory_AutomorphicForms_ReductionFinite
import Definitions.hex_ef.hex_41.Def_GroundTheory_AutomorphicForms_GL2Classical_GrowthReduction
import Definitions.hex_8d.hex_9e.Def_GroundTheory_AutomorphicForms_GL2_IdeleModuleDetOfMemMaxCompact
import Definitions.hex_ee.hex_78.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsAdelicNormVecMulLeMul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic Ad3 Ad3.K Ad3.K.QuadraticBaseChangeGL3 Ad3.K.QuadraticBaseChangeGL3.Th
open GroundTheory.Automorphic.GodementSection (localChar)
open GroundTheory.Automorphic.Reduction (finAt infAt maxCompact)
open GroundTheory.Automorphic.GLnLocal (integralGL)
open Ad3.R (G2 Jd md KA LInv IsLoc2 pt)
open scoped NumberField.AdeleRing ValuativeRel
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.IwasawaBound
open Matrix GroundTheory.Automorphic.Reduction GroundTheory.Automorphic.AutomorphicForm

theorem GlobalTheory.CompanionTheory.IwasawaBound.md_mul (a b : Jd) : md (a * b) = md a * md b := by sorry
