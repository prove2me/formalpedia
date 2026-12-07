-- Prove2me | Theorems.hex_7b.hex_51.Thm_GlobalTheory_CompanionTheory_Parseval_Ibp_dot_add_smul
-- name    : GlobalTheory.CompanionTheory.Parseval.Ibp.dot_add_smul
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T14:12:29.606985+00:00
-- url     : https://prove2.me/theorems/7b51690e-2d34-5372-9cea-2827cee150c7
-- title:
--   Ibp: dot add smul
-- statement:
--   The Ibp construction uses the dot add smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IntegrableCatPhase.lean#L91-L94
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IntegrableCatPhase.lean#L91-L94

import Mathlib
import Definitions.hex_f7.hex_2f.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_RealLocalIntegrals_RealGammaLimits_UnipotentTateFunctionalEquation
import Definitions.hex_d3.hex_48.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_RealLocalIntegrals_RealGammaLimits_FunctionalEquationGL2GL1Complex
import Definitions.hex_0c.hex_d5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GauIntegrable
import Definitions.hex_b8.hex_0e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegrableCatPhase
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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Parseval GlobalTheory.CompanionTheory.Parseval.Ibp
open Ad3 Ad3.LR

theorem GlobalTheory.CompanionTheory.Parseval.Ibp.dot_add_smul (ξ y : Fin 2 → ℝ) (j : Fin 2) (t : ℝ) :
    ξ 0 * (y + t • Pi.single j (1 : ℝ) : Fin 2 → ℝ) 0 + ξ 1 * (y + t • Pi.single j (1 : ℝ) : Fin 2 → ℝ) 1 =
      (ξ 0 * y 0 + ξ 1 * y 1) + t * ξ j := by sorry
