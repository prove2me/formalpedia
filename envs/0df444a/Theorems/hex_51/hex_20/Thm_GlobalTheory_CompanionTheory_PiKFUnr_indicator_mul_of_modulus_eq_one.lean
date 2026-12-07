-- Prove2me | Theorems.hex_51.hex_20.Thm_GlobalTheory_CompanionTheory_PiKFUnr_indicator_mul_of_modulus_eq_one
-- name    : GlobalTheory.CompanionTheory.PiKFUnr.indicator_mul_of_modulus_eq_one
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T16:13:38.248051+00:00
-- url     : https://prove2.me/theorems/512038d6-e3a2-5b05-aef0-fe6a87122cca
-- title:
--   Pi KFUnr: indicator mul of modulus eq one
-- statement:
--   The Pi KFUnr construction uses the indicator mul of modulus eq one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FieldInducedMaxCompactVector.lean#L11-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FieldInducedMaxCompactVector.lean#L11-L22

import Mathlib
import Definitions.hex_7b.hex_6e.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_KFiniteThetaLifts_PureThetaTransfer_REALTH
import Definitions.hex_39.hex_bc.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FieldInducedMaxCompactVector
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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.PiKFUnr

theorem GlobalTheory.CompanionTheory.PiKFUnr.indicator_mul_of_modulus_eq_one {K : Type} [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] {t : K} (ht : modulus t = 1) (y : K) :
    Set.indicator {x : K | x ∈ 𝒪[K]} (1 : K → ℂ) (y * t) =
      Set.indicator {x : K | x ∈ 𝒪[K]} (1 : K → ℂ) y := by sorry
