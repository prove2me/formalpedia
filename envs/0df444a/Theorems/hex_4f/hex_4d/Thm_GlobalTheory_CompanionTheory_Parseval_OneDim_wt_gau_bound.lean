-- Prove2me | Theorems.hex_4f.hex_4d.Thm_GlobalTheory_CompanionTheory_Parseval_OneDim_wt_gau_bound
-- name    : GlobalTheory.CompanionTheory.Parseval.OneDim.wt_gau_bound
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T14:13:00.529001+00:00
-- url     : https://prove2.me/theorems/4f4d2950-7bab-5e51-b9ad-7921fb35e4a3
-- title:
--   One Dim: wt gau bound
-- statement:
--   The One Dim construction uses the wt gau bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ProfileIntegrable.lean#L103-L123
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ProfileIntegrable.lean#L103-L123

import Mathlib
import Definitions.hex_f7.hex_2f.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_RealLocalIntegrals_RealGammaLimits_UnipotentTateFunctionalEquation
import Definitions.hex_d3.hex_48.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_RealLocalIntegrals_RealGammaLimits_FunctionalEquationGL2GL1Complex
import Definitions.hex_0c.hex_d5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GauIntegrable
import Definitions.hex_09.hex_b0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ProfileIntegrable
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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Parseval GlobalTheory.CompanionTheory.Parseval.OneDim
open GlobalTheory.CompanionTheory.Parseval

theorem GlobalTheory.CompanionTheory.Parseval.OneDim.wt_gau_bound :
    ∃ C : ℝ, ∀ ε a l : ℝ, 0 < ε → 0 < a → l ≠ 0 →
      ∫ ζ : ℝ, GlobalTheory.CompanionTheory.Parseval.wt a l ζ * GlobalTheory.CompanionTheory.Parseval.gau ε ζ ≤ C * (a / |l|) := by sorry
