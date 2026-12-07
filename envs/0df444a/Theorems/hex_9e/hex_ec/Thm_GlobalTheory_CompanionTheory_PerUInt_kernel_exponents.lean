-- Prove2me | Theorems.hex_9e.hex_ec.Thm_GlobalTheory_CompanionTheory_PerUInt_kernel_exponents
-- name    : GlobalTheory.CompanionTheory.PerUInt.kernel_exponents
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T14:35:43.911854+00:00
-- url     : https://prove2.me/theorems/9eec8796-ef2c-575c-9fdd-28fb62757721
-- title:
--   Per UInt: kernel exponents
-- statement:
--   The Per UInt construction uses the kernel exponents property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/PeriodIntegrandMajorant.lean#L43-L69
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/PeriodIntegrandMajorant.lean#L43-L69

import Mathlib
import Definitions.hex_f7.hex_2f.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_RealLocalIntegrals_RealGammaLimits_UnipotentTateFunctionalEquation
import Definitions.hex_d3.hex_48.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_RealLocalIntegrals_RealGammaLimits_FunctionalEquationGL2GL1Complex
import Definitions.hex_d8.hex_dc.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ValMeasurableEmbedding
import Definitions.hex_a9.hex_a7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AbsIntegralTranslatesBound
import Definitions.hex_d0.hex_1c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegrablePhi
import Definitions.hex_0e.hex_11.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PrimitiveIntegralBoundOfParts
import Definitions.hex_44.hex_dc.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PeriodIntegrandMajorant
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.PerUInt

theorem GlobalTheory.CompanionTheory.PerUInt.kernel_exponents (k : ℕ) (σ Y c E : ℝ) (hY : 0 < Y) (hc : 0 < c) :
    (Y ^ ((2 * (k : ℝ) - 1) / 2) * E) * (Y * c) ^ (-(3 : ℝ) / 2) *
        ((c / 2) ^ ((1 : ℝ) / 2) / (Y * c)) ^ (σ - 1) =
      2 ^ ((1 - σ) / 2) * (Y ^ ((k : ℝ) - 1 - σ) * E * c ^ (-1 - σ / 2)) := by sorry
