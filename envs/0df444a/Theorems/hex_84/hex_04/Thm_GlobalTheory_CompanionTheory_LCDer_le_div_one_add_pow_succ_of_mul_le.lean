-- Prove2me | Theorems.hex_84.hex_04.Thm_GlobalTheory_CompanionTheory_LCDer_le_div_one_add_pow_succ_of_mul_le
-- name    : GlobalTheory.CompanionTheory.LCDer.le_div_one_add_pow_succ_of_mul_le
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T15:46:57.176541+00:00
-- url     : https://prove2.me/theorems/8404c390-7671-5019-9d60-a8856efd1b95
-- title:
--   LCDer: le div one add pow succ of mul le
-- statement:
--   The LCDer construction uses the le div one add pow succ of mul le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/HasDerivative.lean#L345-L351
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/HasDerivative.lean#L345-L351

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

theorem GlobalTheory.CompanionTheory.LCDer.le_div_one_add_pow_succ_of_mul_le {a u v c S : ℝ} (ha : 0 ≤ a) (hu : 0 < u) (hc : 0 ≤ c) (huv : u ≤ c * v)
    (h : v ^ 7 * a ≤ S) : a ≤ c ^ 7 * S * u ^ (-(7 : ℝ)) := by sorry
