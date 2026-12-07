-- Prove2me | Theorems.hex_49.hex_43.Thm_GlobalTheory_CompanionTheory_WmFE_range_val
-- name    : GlobalTheory.CompanionTheory.WmFE.range_val
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T08:08:29.704513+00:00
-- url     : https://prove2.me/theorems/494308b7-fc48-533d-b7ae-2478dded715e
-- title:
--   Wm FE: range val
-- statement:
--   The Wm FE construction uses the range val property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RealLocalFunctionalEquation.lean#L15-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RealLocalFunctionalEquation.lean#L15-L21

import Mathlib
import Definitions.hex_d3.hex_48.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_RealLocalIntegrals_RealGammaLimits_FunctionalEquationGL2GL1Complex
import Definitions.hex_ec.hex_38.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RealLocalFunctionalEquation
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Complex Set
open Ad3 Ad3.LR Ad3.LR.C
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.WmFE

theorem GlobalTheory.CompanionTheory.WmFE.range_val : range (Units.val : ℝˣ → ℝ) = {0}ᶜ := by sorry
