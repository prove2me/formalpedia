-- Prove2me | Theorems.hex_96.hex_84.Thm_GlobalTheory_CompanionTheory_RealTh_chC_pos
-- name    : GlobalTheory.CompanionTheory.RealTh.chC_pos
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T16:14:00.401891+00:00
-- url     : https://prove2.me/theorems/96848159-5a84-5b37-8381-37df68d348fa
-- title:
--   Real Th: ch C pos
-- statement:
--   The Real Th construction uses the ch C pos property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RealWeilThetaRealization.lean#L437-L442
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RealWeilThetaRealization.lean#L437-L442

import Mathlib
import Definitions.hex_7b.hex_6e.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_KFiniteThetaLifts_PureThetaTransfer_REALTH
import Definitions.hex_70.hex_c8.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ImportsSideMore
import Definitions.hex_89.hex_52.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RealWeilThetaRealization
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
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RealTh

theorem GlobalTheory.CompanionTheory.RealTh.chC_pos (n : ℤ) (s : ℂ) (r : ℝ) (hr : 0 < r) (h : (r : ℂ) ≠ 0) :
    chC n s (Units.mk0 (r : ℂ) h) = ((r ^ 2 : ℝ) : ℂ) ^ s := by sorry
