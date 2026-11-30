-- Prove2me | Theorems.hex_49.hex_64.Thm_UpperTheory_Esk_DiagonalTermsContribution_comm_diag
-- name    : UpperTheory.Esk.DiagonalTermsContribution.comm_diag
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T00:03:57.383943+00:00
-- url     : https://prove2.me/theorems/4964954c-eb05-4b57-a0bf-0fc70518f55f
-- title:
--   Diagonal Terms Contribution: comm diag
-- statement:
--   The Diagonal Terms Contribution construction uses the comm diag property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/JacquetLanglands/TorusKernels/DiagonalTermsContributionProof.lean#L21-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/JacquetLanglands/TorusKernels/DiagonalTermsContributionProof.lean#L21-L34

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

theorem UpperTheory.Esk.DiagonalTermsContribution.comm_diag (m d : GL (Fin 2) ℝ) (h1 : d 0 1 = 0) (h2 : d 1 0 = 0) (h3 : d 0 0 ≠ d 1 1)
    (h : m * d = d * m) : m 0 1 = 0 ∧ m 1 0 = 0 := by sorry
