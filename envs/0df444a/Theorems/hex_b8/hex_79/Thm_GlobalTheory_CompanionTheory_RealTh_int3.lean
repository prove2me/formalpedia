-- Prove2me | Theorems.hex_b8.hex_79.Thm_GlobalTheory_CompanionTheory_RealTh_int3
-- name    : GlobalTheory.CompanionTheory.RealTh.int3
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T16:13:49.655246+00:00
-- url     : https://prove2.me/theorems/b8799a7b-8973-5aef-bb7f-4bb92abd871d
-- title:
--   Real Th: int3
-- statement:
--   The Real Th construction uses the int3 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RealWeilThetaRealization.lean#L129-L137
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RealWeilThetaRealization.lean#L129-L137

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

theorem GlobalTheory.CompanionTheory.RealTh.int3 {f₁ f₂ f₃ : ℂ → ℂ} (h₁ : Integrable f₁) (h₂ : Integrable f₂) (h₃ : Integrable f₃)
    (c₁ c₂ c₃ : ℂ) : ∫ u, (c₁ * f₁ u + c₂ * f₂ u + c₃ * f₃ u) =
      (c₁ * ∫ u, f₁ u) + (c₂ * ∫ u, f₂ u) + (c₃ * ∫ u, f₃ u) := by sorry
