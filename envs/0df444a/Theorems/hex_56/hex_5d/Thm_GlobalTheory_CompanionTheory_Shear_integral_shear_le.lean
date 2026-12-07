-- Prove2me | Theorems.hex_56.hex_5d.Thm_GlobalTheory_CompanionTheory_Shear_integral_shear_le
-- name    : GlobalTheory.CompanionTheory.Shear.integral_shear_le
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T14:35:41.479896+00:00
-- url     : https://prove2.me/theorems/565d7aef-9d9c-5711-939c-9a6a5baed3ab
-- title:
--   Shear: integral shear le
-- statement:
--   The Shear construction uses the integral shear le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/WeightedDoubleIntegralBound.lean#L87-L112
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/WeightedDoubleIntegralBound.lean#L87-L112

import Mathlib
import Definitions.hex_f7.hex_2f.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_RealLocalIntegrals_RealGammaLimits_UnipotentTateFunctionalEquation
import Definitions.hex_d3.hex_48.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_RealLocalIntegrals_RealGammaLimits_FunctionalEquationGL2GL1Complex
import Definitions.hex_d8.hex_dc.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ValMeasurableEmbedding
import Definitions.hex_a9.hex_a7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AbsIntegralTranslatesBound
import Definitions.hex_d0.hex_1c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegrablePhi
import Definitions.hex_02.hex_40.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WeightedDoubleIntegralBound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Shear

theorem GlobalTheory.CompanionTheory.Shear.integral_shear_le (g φ : ℝ → ℝ) (hg : Measurable g) (hφ : Measurable φ)
    (hgi : Integrable g) (hφi : Integrable φ)
    (hg0 : ∀ x, 0 ≤ g x) (hφ0 : ∀ x, 0 ≤ φ x) (hφ1 : ∀ x, φ x ≤ 1)
    (α β : ℝ) (hα : α ≠ 0) (hβ : β ≠ 0) :
    Integrable (fun p : ℝ × ℝ => g (α * p.2 - β * p.1) * (φ p.1 * φ p.2)) ∧
    ∫ p : ℝ × ℝ, g (α * p.2 - β * p.1) * (φ p.1 * φ p.2)
      ≤ (∫ x, g x) * (∫ x, φ x) / max |α| |β| := by sorry
