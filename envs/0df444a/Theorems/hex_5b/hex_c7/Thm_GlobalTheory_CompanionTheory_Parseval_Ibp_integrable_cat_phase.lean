-- Prove2me | Theorems.hex_5b.hex_c7.Thm_GlobalTheory_CompanionTheory_Parseval_Ibp_integrable_cat_phase
-- name    : GlobalTheory.CompanionTheory.Parseval.Ibp.integrable_cat_phase
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T14:12:21.749696+00:00
-- url     : https://prove2.me/theorems/5bc7624f-7e4f-51ee-9dc7-e2647b862e28
-- title:
--   Ibp: integrable cat phase
-- statement:
--   The Ibp construction uses the integrable cat phase property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IntegrableCatPhase.lean#L70-L75
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IntegrableCatPhase.lean#L70-L75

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

theorem GlobalTheory.CompanionTheory.Parseval.Ibp.integrable_cat_phase (Φ : Sw) (A : M22) (ξ : Fin 2 → ℝ) :
    Integrable (fun y : Fin 2 → ℝ => Φ (cat A y) * phase ξ y) := by sorry
