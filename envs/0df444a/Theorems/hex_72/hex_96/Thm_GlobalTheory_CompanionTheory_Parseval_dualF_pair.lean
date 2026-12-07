-- Prove2me | Theorems.hex_72.hex_96.Thm_GlobalTheory_CompanionTheory_Parseval_dualF_pair
-- name    : GlobalTheory.CompanionTheory.Parseval.dualF_pair
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T14:12:44.410927+00:00
-- url     : https://prove2.me/theorems/7296cdde-03b8-5ac9-b32f-076f4b625934
-- title:
--   Parseval: dual F pair
-- statement:
--   The Parseval construction uses the dual F pair property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/OfMulBlk.lean#L18-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/OfMulBlk.lean#L18-L26

import Mathlib
import Definitions.hex_f7.hex_2f.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_RealLocalIntegrals_RealGammaLimits_UnipotentTateFunctionalEquation
import Definitions.hex_d3.hex_48.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_RealLocalIntegrals_RealGammaLimits_FunctionalEquationGL2GL1Complex
import Definitions.hex_0c.hex_d5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GauIntegrable
import Definitions.hex_50.hex_7b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_OfMulBlk
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Parseval
open Ad3 Ad3.LR Ad3.LR.C

theorem GlobalTheory.CompanionTheory.Parseval.dualF_pair (h : M22) (ζ : ℝ) (z : Fin 2 → ℝ) (hd : (Matrix.of h).det ≠ 0) :
    ζ * z 0 + z 1 = dualF h ζ 0 * (h 0 0 * z 0 + h 0 1 * z 1) +
      dualF h ζ 1 * (h 1 0 * z 0 + h 1 1 * z 1) := by sorry
