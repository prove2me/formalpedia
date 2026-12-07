-- Prove2me | Theorems.hex_9d.hex_01.Thm_GlobalTheory_CompanionTheory_Parseval_GaussRep_Ae_eq_integral_gau
-- name    : GlobalTheory.CompanionTheory.Parseval.GaussRep.Ae_eq_integral_gau
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T14:12:42.191949+00:00
-- url     : https://prove2.me/theorems/9d0145be-e4f8-5d08-b055-5f0792b048ee
-- title:
--   Gauss Rep: Ae eq integral gau
-- statement:
--   The Gauss Rep construction uses the Ae eq integral gau property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/AeEqIntegralGau.lean#L139-L181
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/AeEqIntegralGau.lean#L139-L181

import Mathlib
import Definitions.hex_f7.hex_2f.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_RealLocalIntegrals_RealGammaLimits_UnipotentTateFunctionalEquation
import Definitions.hex_d3.hex_48.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_RealLocalIntegrals_RealGammaLimits_FunctionalEquationGL2GL1Complex
import Definitions.hex_0c.hex_d5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GauIntegrable
import Definitions.hex_f1.hex_d0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AeEqIntegralGau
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
open Complex Ad3 Ad3.LR Ad3.LR.C
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Parseval GlobalTheory.CompanionTheory.Parseval.GaussRep

theorem GlobalTheory.CompanionTheory.Parseval.GaussRep.Ae_eq_integral_gau : ∀ (Φ : Ad3.LR.Sw) (ε : ℝ) (h : Ad3.LR.M22) (v : ℝ), 0 < ε →
    (Matrix.of h).det ≠ 0 → Ad3.LR.C.Ae Φ ε h v =
      ∫ ζ : ℝ, (GlobalTheory.CompanionTheory.Parseval.gau ε ζ : ℂ) * Ad3.psiR (ζ * v) * GlobalTheory.CompanionTheory.Parseval.gz Φ h ζ := by sorry
