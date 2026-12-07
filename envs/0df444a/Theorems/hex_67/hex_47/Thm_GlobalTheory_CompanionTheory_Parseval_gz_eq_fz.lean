-- Prove2me | Theorems.hex_67.hex_47.Thm_GlobalTheory_CompanionTheory_Parseval_gz_eq_fz
-- name    : GlobalTheory.CompanionTheory.Parseval.gz_eq_fz
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T14:12:29.660657+00:00
-- url     : https://prove2.me/theorems/6747e472-6270-5ef2-8ff3-a698531c9a0a
-- title:
--   Parseval: gz eq fz
-- statement:
--   The Parseval construction uses the gz eq fz property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/OfMulBlk.lean#L28-L61
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/OfMulBlk.lean#L28-L61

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

theorem GlobalTheory.CompanionTheory.Parseval.gz_eq_fz : ∀ (Φ : Ad3.LR.Sw) (h : Ad3.LR.M22) (ζ : ℝ), (Matrix.of h).det ≠ 0 →
    GlobalTheory.CompanionTheory.Parseval.gz Φ h ζ = ((|(Matrix.of h).det|⁻¹ : ℝ) : ℂ) *
      GlobalTheory.CompanionTheory.Parseval.fz Φ h (GlobalTheory.CompanionTheory.Parseval.dualF h ζ) := by sorry
