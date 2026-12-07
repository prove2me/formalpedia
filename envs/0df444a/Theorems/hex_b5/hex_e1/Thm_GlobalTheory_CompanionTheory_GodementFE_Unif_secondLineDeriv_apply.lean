-- Prove2me | Theorems.hex_b5.hex_e1.Thm_GlobalTheory_CompanionTheory_GodementFE_Unif_secondLineDeriv_apply
-- name    : GlobalTheory.CompanionTheory.GodementFE.Unif.secondLineDeriv_apply
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T14:31:46.09423+00:00
-- url     : https://prove2.me/theorems/b5e16c39-09ed-5b3e-9cb4-2ff748ef9818
-- title:
--   Unif: second Line Deriv apply
-- statement:
--   The Unif construction uses the second Line Deriv apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/PartialFourierBoundSeminorm.lean#L172-L175
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/PartialFourierBoundSeminorm.lean#L172-L175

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

theorem GlobalTheory.CompanionTheory.GodementFE.Unif.secondLineDeriv_apply (e : ℂ) (f : Sp) :
    T2 e f = LineDeriv.lineDerivOp (![0, e] : Fin 2 → ℂ)
      (LineDeriv.lineDerivOp (![0, e] : Fin 2 → ℂ) f) := by sorry
