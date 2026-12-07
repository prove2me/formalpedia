-- Prove2me | Theorems.hex_51.hex_63.Thm_GlobalTheory_CompanionTheory_Parseval_norm_le_norm_cat_right
-- name    : GlobalTheory.CompanionTheory.Parseval.norm_le_norm_cat_right
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T14:10:42.102632+00:00
-- url     : https://prove2.me/theorems/5163f182-fe31-5c49-8cf3-a6419141261a
-- title:
--   Parseval: norm le norm cat right
-- statement:
--   The Parseval construction uses the norm le norm cat right property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/NormLeNormCatRight.lean#L20-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/NormLeNormCatRight.lean#L20-L23

import Mathlib
import Definitions.hex_f7.hex_2f.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_RealLocalIntegrals_RealGammaLimits_UnipotentTateFunctionalEquation
import Definitions.hex_d3.hex_48.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_RealLocalIntegrals_RealGammaLimits_FunctionalEquationGL2GL1Complex
import Definitions.hex_0c.hex_d5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GauIntegrable
import Definitions.hex_01.hex_62.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NormLeNormCatRight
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

theorem GlobalTheory.CompanionTheory.Parseval.norm_le_norm_cat_right (A : Ad3.LR.M22) (y : Fin 2 → ℝ) : ‖y‖ ≤ ‖cat A y‖ := by sorry
