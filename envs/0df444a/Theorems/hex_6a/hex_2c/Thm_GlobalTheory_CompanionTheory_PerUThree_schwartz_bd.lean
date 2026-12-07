-- Prove2me | Theorems.hex_6a.hex_2c.Thm_GlobalTheory_CompanionTheory_PerUThree_schwartz_bd
-- name    : GlobalTheory.CompanionTheory.PerUThree.schwartz_bd
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T08:14:49.481344+00:00
-- url     : https://prove2.me/theorems/6a2c2526-1c92-52f7-8cb8-a741affdbdf4
-- title:
--   Per UThree: schwartz bd
-- statement:
--   The Per UThree construction uses the schwartz bd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/PeriodUnipotentThirdPart.lean#L188-L193
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/PeriodUnipotentThirdPart.lean#L188-L193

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

theorem GlobalTheory.CompanionTheory.PerUThree.schwartz_bd (S : 𝓢(E2, ℂ)) (k : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ y, (1 + ‖y‖) ^ k * ‖S y‖ ≤ C := by sorry
