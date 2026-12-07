-- Prove2me | Theorems.hex_70.hex_bd.Thm_GlobalTheory_CompanionTheory_PerUThree_integral_fubini_last_coordinate
-- name    : GlobalTheory.CompanionTheory.PerUThree.integral_fubini_last_coordinate
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T08:13:59.818273+00:00
-- url     : https://prove2.me/theorems/70bde749-c54b-5446-9b69-0fc339ecec1c
-- title:
--   Per UThree: integral fubini last coordinate
-- statement:
--   The Per UThree construction uses the integral fubini last coordinate property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/PeriodUnipotentThirdPart.lean#L263-L270
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/PeriodUnipotentThirdPart.lean#L263-L270

import Mathlib
import Definitions.hex_f7.hex_2f.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_RealLocalIntegrals_RealGammaLimits_UnipotentTateFunctionalEquation
import Definitions.hex_d3.hex_48.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_RealLocalIntegrals_RealGammaLimits_FunctionalEquationGL2GL1Complex
import Definitions.hex_d8.hex_dc.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ValMeasurableEmbedding
import Definitions.hex_d3.hex_9f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PeriodUnipotentThirdPart
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Complex Ad3 Ad3.LR Ad3.LR.C
open scoped FourierTransform SchwartzMap RealInnerProductSpace
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.PerUThree

theorem GlobalTheory.CompanionTheory.PerUThree.integral_fubini_last_coordinate {Ψ : M23 → ℂ} {h : M22} {W : ℝ → ℂ}
    (hJ : Integrable (fun p : ℝ × ℝ => W p.2 * gx Ψ h ![p.1, p.2])) :
    ∫ x, W (x 1) * gx Ψ h x = ∫ w, W w * Qf Ψ h w := by sorry
