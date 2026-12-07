-- Prove2me | Theorems.hex_b7.hex_c2.Thm_GlobalTheory_CompanionTheory_LCDer_hasFDerivAt_normSq_det
-- name    : GlobalTheory.CompanionTheory.LCDer.hasFDerivAt_normSq_det
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T15:48:33.158862+00:00
-- url     : https://prove2.me/theorems/b7c2382f-1f3f-5dc2-8675-3ae2169cd278
-- title:
--   LCDer: has FDeriv At norm Sq det
-- statement:
--   The LCDer construction uses the has FDeriv At norm Sq det property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/HasDerivative.lean#L234-L263
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/HasDerivative.lean#L234-L263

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

theorem GlobalTheory.CompanionTheory.LCDer.hasFDerivAt_normSq_det {M : complexMatrix3} (hM : (Matrix.of M).det ≠ 0) :
    HasFDerivAt (fun M' : complexMatrix3 => ((‖(Matrix.of M').det‖ ^ 2 : ℝ) : ℂ))
      (((‖(Matrix.of M).det‖ ^ 2 : ℝ) : ℂ) • ∑ i, (ell M i i + ellc M i i)) M := by sorry
