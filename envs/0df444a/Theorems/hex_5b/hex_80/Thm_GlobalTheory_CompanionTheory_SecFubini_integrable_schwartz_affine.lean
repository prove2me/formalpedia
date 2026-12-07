-- Prove2me | Theorems.hex_5b.hex_80.Thm_GlobalTheory_CompanionTheory_SecFubini_integrable_schwartz_affine
-- name    : GlobalTheory.CompanionTheory.SecFubini.integrable_schwartz_affine
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T08:20:55.126609+00:00
-- url     : https://prove2.me/theorems/5b80f232-3573-5a76-b5d6-cdd619e21df2
-- title:
--   Sec Fubini: integrable schwartz affine
-- statement:
--   The Sec Fubini construction uses the integrable schwartz affine property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SectionQuotientComplex.lean#L23-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SectionQuotientComplex.lean#L23-L35

import Mathlib
import Definitions.hex_5c.hex_cc.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_LocallyConstantMajorants_GammaSplitting_ComplexMatrixMajorantIntegrable
import Definitions.hex_3a.hex_5f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SectionQuotientComplex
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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SecFubini
open Ad3.K Ad3.K.LC Ad3.K.LC.C

theorem GlobalTheory.CompanionTheory.SecFubini.integrable_schwartz_affine {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (μ : Measure E) [μ.HasTemperateGrowth] (A : E →ₗ[ℝ] F) (hA : Function.Injective A)
    (c : F) (Ψ : SchwartzMap F ℂ) : Integrable (fun p => Ψ (A p + c)) μ := by sorry
