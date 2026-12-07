-- Prove2me | Theorems.hex_aa.hex_75.Thm_GlobalTheory_CompanionTheory_GodementFE_Unif_exists_P6_comp_le_mul_seminorm
-- name    : GlobalTheory.CompanionTheory.GodementFE.Unif.exists_P6_comp_le_mul_seminorm
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T14:32:29.061323+00:00
-- url     : https://prove2.me/theorems/aa757977-7c02-5632-bd44-5c6d18318915
-- title:
--   Unif: exists P6 comp le mul seminorm
-- statement:
--   The Unif construction uses the exists P6 comp le mul seminorm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/PartialFourierBoundSeminorm.lean#L56-L66
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/PartialFourierBoundSeminorm.lean#L56-L66

import Mathlib
import Definitions.hex_5c.hex_cc.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_LocallyConstantMajorants_GammaSplitting_ComplexMatrixMajorantIntegrable
import Definitions.hex_77.hex_ea.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegrableMulCIff
import Definitions.hex_f8.hex_16.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PartialFourierBoundSeminorm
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
open Ad3.K Ad3.K.LC Ad3.K.LC.C GlobalTheory.CompanionTheory.GodementFE
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GodementFE GlobalTheory.CompanionTheory.GodementFE.Unif

theorem GlobalTheory.CompanionTheory.GodementFE.Unif.exists_P6_comp_le_mul_seminorm (T : Sp →L[ℝ] Sp) :
    ∃ (N : ℕ) (D : ℝ), 0 ≤ D ∧ ∀ f : Sp, P6 (T f) ≤ D * pS N f := by sorry
