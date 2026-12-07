-- Prove2me | Theorems.hex_67.hex_1f.Thm_GlobalTheory_CompanionTheory_SecToC_det_g
-- name    : GlobalTheory.CompanionTheory.SecToC.det_g
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T14:06:25.993538+00:00
-- url     : https://prove2.me/theorems/671fc99e-9220-51c9-bc12-514825ef066a
-- title:
--   Sec To C: det g
-- statement:
--   The Sec To C construction uses the det g property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SecondIntegralOfFubini.lean#L255-L269
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SecondIntegralOfFubini.lean#L255-L269

import Mathlib
import Definitions.hex_00.hex_c1.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_LocallyConstantMajorants_SmoothMajorants_Bounds
import Definitions.hex_b0.hex_2b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SecondIntegralOfFubini
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SecToC
open Ad3.K.LC Ad3.K.LC.B

theorem GlobalTheory.CompanionTheory.SecToC.det_g (a b : ℂˣ) (o : GL (Fin 3) ℂ) (ho : o ∈ Ad3.K.U3) :
    ‖((Ad3.dg (a * b) b 1 * o : GL (Fin 3) ℂ) : Matrix (Fin 3) (Fin 3) ℂ).det‖ ^ 2 =
      ‖(a : ℂ)‖ ^ 2 * ‖(b : ℂ)‖ ^ 4 := by sorry
