-- Prove2me | Theorems.hex_56.hex_89.Thm_GlobalTheory_CompanionTheory_RealTh_ibp
-- name    : GlobalTheory.CompanionTheory.RealTh.ibp
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T16:14:00.471254+00:00
-- url     : https://prove2.me/theorems/5689fce8-f351-51d5-9dfc-8384af373a64
-- title:
--   Real Th: ibp
-- statement:
--   The Real Th construction uses the ibp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RealWeilThetaRealization.lean#L114-L127
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RealWeilThetaRealization.lean#L114-L127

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

theorem GlobalTheory.CompanionTheory.RealTh.ibp (A : ℂ) (hA : 0 < A.re) (β : ℝ) (m : ℕ) (v : ℂ) :
    ∫ u : ℂ, conj u ^ m * (gE A (Complex.I * β) u *
        (-A * (v * conj u + u * conj v) + (Complex.I * β) * (v + conj v))) =
      - ∫ u : ℂ, ((m : ℂ) * conj u ^ (m - 1) * conj v) * gE A (Complex.I * β) u := by sorry
