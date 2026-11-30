-- Prove2me | Theorems.hex_7b.hex_78.Thm_UpperTheory_Esk_DiagonalTermsContribution_diag_of
-- name    : UpperTheory.Esk.DiagonalTermsContribution.diag_of
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T00:03:39.949192+00:00
-- url     : https://prove2.me/theorems/7b78d44f-7d8b-5e7e-97ca-b2218eb2c318
-- title:
--   Diagonal Terms Contribution: diag of
-- statement:
--   The Diagonal Terms Contribution construction uses the diag of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/JacquetLanglands/TorusKernels/DiagonalTermsContributionProof.lean#L36-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/JacquetLanglands/TorusKernels/DiagonalTermsContributionProof.lean#L36-L43

import Definitions.hex_8a.hex_87.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_MultivariableReproducingFormula
import Definitions.hex_12.hex_94.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_DiagonalTermsContributionProof
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix
open scoped ENNReal NNReal ComplexConjugate
open UpperTheory UpperTheory.Esk UpperTheory.Esk.DiagonalTermsContribution
open UpperTheory.Esk

theorem UpperTheory.Esk.DiagonalTermsContribution.diag_of (g : GL (Fin 2) ℝ) (M Dm : Matrix (Fin 2) (Fin 2) ℝ) (hM : M.det ≠ 0)
    (hgM : (g : Matrix (Fin 2) (Fin 2) ℝ) * M = M * Dm) (h1 : Dm 0 1 = 0) (h2 : Dm 1 0 = 0) (h3 : Dm 0 0 ≠ Dm 1 1) :
    ∃ g0 : GL (Fin 2) ℝ, (g0⁻¹ * g * g0) 0 1 = 0 ∧ (g0⁻¹ * g * g0) 1 0 = 0 ∧ (g0⁻¹ * g * g0) 0 0 ≠ (g0⁻¹ * g * g0) 1 1 := by sorry
