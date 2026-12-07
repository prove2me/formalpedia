-- Prove2me | Theorems.hex_d3.hex_0b.Thm_GlobalTheory_CompanionTheory_PrimalIntC_measurable_integral_snd
-- name    : GlobalTheory.CompanionTheory.PrimalIntC.measurable_integral_snd
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T08:22:24.263222+00:00
-- url     : https://prove2.me/theorems/d30ba902-cf8b-5063-b067-e48f59fa3b7f
-- title:
--   Primal Int C: measurable integral snd
-- statement:
--   The Primal Int C construction uses the measurable integral snd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/PrimitiveIntegrableComplex.lean#L110-L113
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/PrimitiveIntegrableComplex.lean#L110-L113

import Mathlib
import Definitions.hex_5c.hex_cc.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_LocallyConstantMajorants_GammaSplitting_ComplexMatrixMajorantIntegrable
import Definitions.hex_95.hex_7a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TateLocalL1
import Definitions.hex_22.hex_78.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PrimitiveIntegrableComplex
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix
open Ad3 Ad3.K Ad3.K.LC Ad3.K.LC.C
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.PrimalIntC

theorem GlobalTheory.CompanionTheory.PrimalIntC.measurable_integral_snd {R : Type*} [MeasurableSpace R] (A : R → ℂ → ℂ)
    (hA : Measurable fun q : R × ℂ => A q.1 q.2) :
    Measurable fun r => ∫ y : ℂ, A r y := by sorry
