-- Prove2me | Theorems.hex_a2.hex_06.Thm_GlobalTheory_CompanionTheory_LamUnr_continuous_of_isUnramifiedChar
-- name    : GlobalTheory.CompanionTheory.LamUnr.continuous_of_isUnramifiedChar
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T17:53:39.037094+00:00
-- url     : https://prove2.me/theorems/a206aff4-5753-5403-87c2-7ad65176d3c6
-- title:
--   Lam Unr: continuous of is Unramified Char
-- statement:
--   The Lam Unr construction uses the continuous of is Unramified Char property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/UnramifiedNormalizationLambda.lean#L15-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/UnramifiedNormalizationLambda.lean#L15-L21

import Mathlib
import Definitions.hex_7b.hex_6e.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_KFiniteThetaLifts_PureThetaTransfer_REALTH
import Definitions.hex_7a.hex_f0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GluePlaces
import Definitions.hex_45.hex_b4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnramifiedNormalizationLambda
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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LamUnr
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]

theorem GlobalTheory.CompanionTheory.LamUnr.continuous_of_isUnramifiedChar {μ : Fˣ →* ℂˣ} (hu : IsUnramifiedChar μ) : Continuous μ := by sorry
