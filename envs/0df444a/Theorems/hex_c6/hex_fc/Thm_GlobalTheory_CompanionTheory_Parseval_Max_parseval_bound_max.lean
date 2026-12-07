-- Prove2me | Theorems.hex_c6.hex_fc.Thm_GlobalTheory_CompanionTheory_Parseval_Max_parseval_bound_max
-- name    : GlobalTheory.CompanionTheory.Parseval.Max.parseval_bound_max
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T14:37:38.503909+00:00
-- url     : https://prove2.me/theorems/c6fccd72-a304-5cde-94a0-36492e367db5
-- title:
--   Max: parseval bound max
-- statement:
--   The Max construction uses the parseval bound max property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ParsevalBoundMax.lean#L68-L188
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ParsevalBoundMax.lean#L68-L188

import Mathlib
import Definitions.hex_f7.hex_2f.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_RealLocalIntegrals_RealGammaLimits_UnipotentTateFunctionalEquation
import Definitions.hex_d3.hex_48.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_RealLocalIntegrals_RealGammaLimits_FunctionalEquationGL2GL1Complex
import Definitions.hex_0c.hex_d5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GauIntegrable
import Definitions.hex_01.hex_62.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NormLeNormCatRight
import Definitions.hex_b8.hex_0e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegrableCatPhase
import Definitions.hex_50.hex_7b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_OfMulBlk
import Definitions.hex_f1.hex_d0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AeEqIntegralGau
import Definitions.hex_09.hex_b0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ProfileIntegrable
import Definitions.hex_23.hex_03.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DualFWeightLe
import Definitions.hex_71.hex_d7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ParsevalBoundMax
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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Parseval GlobalTheory.CompanionTheory.Parseval.Max

theorem GlobalTheory.CompanionTheory.Parseval.Max.parseval_bound_max (Φ : Sw) (N : ℕ) : ∃ C : ℝ, ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∀ (h : M22) (v : ℝ),
    (Matrix.of h).det ≠ 0 →
    ‖Ae Φ ε h v‖ ≤ C * ((max |(Matrix.of h).det|
      (|h 0 0 * h 0 1 + h 1 0 * h 1 1| / Real.sqrt (h 0 1 ^ 2 + h 1 1 ^ 2)))⁻¹ / (1 + ‖h‖) ^ N) := by sorry
