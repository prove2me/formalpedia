-- Prove2me | Theorems.hex_cb.hex_8f.Thm_GlobalTheory_CompanionTheory_PhiInfIso_phiInf_circle
-- name    : GlobalTheory.CompanionTheory.PhiInfIso.phiInf_circle
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T16:13:51.048953+00:00
-- url     : https://prove2.me/theorems/cb8f97c7-4a62-5cb0-ab3a-7c0d5e846b8a
-- title:
--   Phi Inf Iso: phi Inf circle
-- statement:
--   The Phi Inf Iso construction uses the phi Inf circle property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/HasTemperateGrowthConjPow.lean#L46-L64
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/HasTemperateGrowthConjPow.lean#L46-L64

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

theorem GlobalTheory.CompanionTheory.PhiInfIso.phiInf_circle (n : ℤ) (z u : ℂ) (hu : ‖u‖ = 1) :
    PhiInf n (z * u) = u ^ (-n) * PhiInf n z := by sorry
