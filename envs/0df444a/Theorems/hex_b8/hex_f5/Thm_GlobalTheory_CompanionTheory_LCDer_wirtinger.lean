-- Prove2me | Theorems.hex_b8.hex_f5.Thm_GlobalTheory_CompanionTheory_LCDer_wirtinger
-- name    : GlobalTheory.CompanionTheory.LCDer.wirtinger
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T15:48:10.425612+00:00
-- url     : https://prove2.me/theorems/b8f5f577-4417-54b9-af82-70d0d36610be
-- title:
--   LCDer: wirtinger
-- statement:
--   The LCDer construction uses the wirtinger property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/HasDerivative.lean#L70-L86
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/HasDerivative.lean#L70-L86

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

theorem GlobalTheory.CompanionTheory.LCDer.wirtinger (Q : Sw) {M : complexMatrix3} (hM : (Matrix.of M).det ≠ 0) (Z : M23) (q : Fin 2 → ℂ) (m : complexMatrix3) :
    fderiv ℝ (⇑Q) (Rq M (Z, q)) (mulB Z m, 0) = ∑ i, ∑ j,
      (ell M i j m * (PH i j Q (Rq M (Z, q)) - if i = j then Q (Rq M (Z, q)) else 0) +
        ellc M i j m * (PA i j Q (Rq M (Z, q)) - if i = j then Q (Rq M (Z, q)) else 0)) := by sorry
