-- Prove2me | Theorems.hex_8f.hex_d4.Thm_GlobalTheory_CompanionTheory_WmFE_integrableOn_rpow_exp
-- name    : GlobalTheory.CompanionTheory.WmFE.integrableOn_rpow_exp
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T08:08:29.013414+00:00
-- url     : https://prove2.me/theorems/8fd45aaa-e11c-51a0-9aaf-276ab5a0ecd0
-- title:
--   Wm FE: integrable On rpow exp
-- statement:
--   The Wm FE construction uses the integrable On rpow exp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RealLocalFunctionalEquation.lean#L103-L106
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RealLocalFunctionalEquation.lean#L103-L106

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

theorem GlobalTheory.CompanionTheory.WmFE.integrableOn_rpow_exp {σ b : ℝ} (hσ : -1 < σ) (hb : 0 < b) :
    IntegrableOn (fun t : ℝ => t ^ σ * Real.exp (-(b * t))) (Ioi 0) := by sorry
