-- Prove2me | Theorems.hex_81.hex_2d.Thm_GlobalTheory_CompanionTheory_LCDer_hasFDerivAt_G
-- name    : GlobalTheory.CompanionTheory.LCDer.hasFDerivAt_G
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T15:48:18.262376+00:00
-- url     : https://prove2.me/theorems/812d7c11-1816-5678-9ee0-8b0d52df7651
-- title:
--   LCDer: has FDeriv At G
-- statement:
--   The LCDer construction uses the has FDeriv At G property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/HasDerivative.lean#L535-L543
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/HasDerivative.lean#L535-L543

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

theorem GlobalTheory.CompanionTheory.LCDer.hasFDerivAt_G (k : ℕ) (Q : Sw) {M : complexMatrix3} (hM : (Matrix.of M).det ≠ 0) {p : M22 × ℂ}
    (hp : (Matrix.of p.1).det ≠ 0 ∧ p.2 ≠ 0) : HasFDerivAt (fun M' => G k Q M' p) (dG k Q M p) M := by sorry
