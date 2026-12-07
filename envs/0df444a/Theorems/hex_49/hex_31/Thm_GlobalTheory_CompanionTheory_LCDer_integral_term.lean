-- Prove2me | Theorems.hex_49.hex_31.Thm_GlobalTheory_CompanionTheory_LCDer_integral_term
-- name    : GlobalTheory.CompanionTheory.LCDer.integral_term
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T15:46:57.227768+00:00
-- url     : https://prove2.me/theorems/4931eafc-f452-5dd8-b3ab-6be21ddc3db4
-- title:
--   LCDer: integral term
-- statement:
--   The LCDer construction uses the integral term property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/HasDerivative.lean#L467-L472
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/HasDerivative.lean#L467-L472

import Mathlib
import Definitions.hex_00.hex_c1.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_LocallyConstantMajorants_SmoothMajorants_Bounds
import Definitions.hex_a4.hex_78.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SecondIntegrandOfBound
import Definitions.hex_05.hex_29.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SecondFubini
import Definitions.hex_e0.hex_de.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MatrixMulApply
import Definitions.hex_dc.hex_12.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FderivDetEqTraceAdjugate
import Definitions.hex_c7.hex_1b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HasDerivative
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Filter Topology LineDeriv
open Ad3.K Ad3.K.LC Ad3.K.LC.B
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LCDer

theorem GlobalTheory.CompanionTheory.LCDer.integral_term {α : Type*} [MeasurableSpace α] {μ : Measure α} (a : ℂ) (f g : α → ℂ)
    (hf : Integrable f μ) (hg : Integrable g μ) (c : Prop) [Decidable c] :
    ∫ x, a * (f x - if c then g x else 0) ∂μ = a * ((∫ x, f x ∂μ) - if c then ∫ x, g x ∂μ else 0) := by sorry
