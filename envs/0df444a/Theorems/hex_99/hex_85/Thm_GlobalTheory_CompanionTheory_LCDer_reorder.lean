-- Prove2me | Theorems.hex_99.hex_85.Thm_GlobalTheory_CompanionTheory_LCDer_reorder
-- name    : GlobalTheory.CompanionTheory.LCDer.reorder
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T15:46:52.603961+00:00
-- url     : https://prove2.me/theorems/9985286e-5049-5e76-a808-33141a95d0ba
-- title:
--   LCDer: reorder
-- statement:
--   The LCDer construction uses the reorder property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/HasDerivative.lean#L64-L68
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/HasDerivative.lean#L64-L68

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

theorem GlobalTheory.CompanionTheory.LCDer.reorder (Y : Fin 2 → Fin 3 → ℂ) (a : Fin 3 → Fin 3 → ℂ) (u w : Fin 2 → Fin 3 → ℂ) :
    ∑ r, ∑ c, ((∑ i, Y r i * a i c) * u r c + (starRingEnd ℂ) (∑ i, Y r i * a i c) * w r c) =
      ∑ i, ∑ j, (a i j * ∑ r, Y r i * u r j + (starRingEnd ℂ) (a i j) * ∑ r, (starRingEnd ℂ) (Y r i) * w r j) := by sorry
