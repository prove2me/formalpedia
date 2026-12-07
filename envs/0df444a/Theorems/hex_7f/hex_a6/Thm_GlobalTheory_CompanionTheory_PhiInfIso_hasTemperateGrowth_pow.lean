-- Prove2me | Theorems.hex_7f.hex_a6.Thm_GlobalTheory_CompanionTheory_PhiInfIso_hasTemperateGrowth_pow
-- name    : GlobalTheory.CompanionTheory.PhiInfIso.hasTemperateGrowth_pow
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T16:13:48.507789+00:00
-- url     : https://prove2.me/theorems/7fa63859-4533-5385-91a1-590afd298385
-- title:
--   Phi Inf Iso: has Temperate Growth pow
-- statement:
--   The Phi Inf Iso construction uses the has Temperate Growth pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/HasTemperateGrowthConjPow.lean#L31-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/HasTemperateGrowthConjPow.lean#L31-L33

import Definitions.hex_7b.hex_6e.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_KFiniteThetaLifts_PureThetaTransfer_REALTH
import Definitions.hex_f7.hex_70.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HasTemperateGrowthConjPow
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic Ad3 Ad3.K Ad3.K.QuadraticBaseChangeGL3 Ad3.K.QuadraticBaseChangeGL3.Th ComplexConjugate
open GroundTheory.Automorphic.GodementSection (localChar)
open scoped NumberField.AdeleRing ValuativeRel
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.PhiInfIso

theorem GlobalTheory.CompanionTheory.PhiInfIso.hasTemperateGrowth_pow (m : ℕ) :
    Function.HasTemperateGrowth (fun z : ℂ => z ^ m) := by sorry
