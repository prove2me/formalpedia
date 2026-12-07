-- Prove2me | Theorems.hex_99.hex_2f.Thm_GlobalTheory_CompanionTheory_LCDer_G_bound
-- name    : GlobalTheory.CompanionTheory.LCDer.G_bound
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T15:47:25.897075+00:00
-- url     : https://prove2.me/theorems/992f35ca-6324-56bb-9b5a-071db05b66fe
-- title:
--   LCDer: G bound
-- statement:
--   The LCDer construction uses the G bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/HasDerivative.lean#L524-L533
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/HasDerivative.lean#L524-L533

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

theorem GlobalTheory.CompanionTheory.LCDer.G_bound (k : ℕ) {Q : Sw} {M M' : complexMatrix3} {C : ℝ} {N : ℕ}
    (hC : ∀ M' ∈ nb M, ∀ (h : M22) (t : ℂ), (Matrix.of h).det ≠ 0 → t ≠ 0 → ‖J Q M' h t‖ ≤ C * jm N h t 1 1)
    (hM' : M' ∈ nb M) {p : M22 × ℂ} (hp : (Matrix.of p.1).det ≠ 0 ∧ p.2 ≠ 0) :
    ‖G k Q M' p‖ ≤ C * ((‖(Matrix.of p.1).det‖ ^ 2)⁻¹ * jm N p.1 p.2 1 1) := by sorry
