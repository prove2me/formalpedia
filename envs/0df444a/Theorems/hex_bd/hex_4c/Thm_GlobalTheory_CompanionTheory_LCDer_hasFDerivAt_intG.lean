-- Prove2me | Theorems.hex_bd.hex_4c.Thm_GlobalTheory_CompanionTheory_LCDer_hasFDerivAt_intG
-- name    : GlobalTheory.CompanionTheory.LCDer.hasFDerivAt_intG
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T15:47:57.921746+00:00
-- url     : https://prove2.me/theorems/bd4c7723-aa63-591c-82a9-5d8407922e30
-- title:
--   LCDer: has FDeriv At int G
-- statement:
--   The LCDer construction uses the has FDeriv At int G property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/HasDerivative.lean#L545-L645
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/HasDerivative.lean#L545-L645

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

theorem GlobalTheory.CompanionTheory.LCDer.hasFDerivAt_intG (hI : IbpBound) (hMj : MajScaled) (k : ℕ) (Ψ : Sw) {M : complexMatrix3}
    (hM : (Matrix.of M).det ≠ 0) :
    HasFDerivAt (fun M' => ∫ p, G k Ψ M' p)
      (∑ i, ∑ j, (((∫ p, G k (PH i j Ψ) M p) - if i = j then ∫ p, G k Ψ M p else 0) • ell M i j +
        ((∫ p, G k (PA i j Ψ) M p) - if i = j then ∫ p, G k Ψ M p else 0) • ellc M i j)) M := by sorry
