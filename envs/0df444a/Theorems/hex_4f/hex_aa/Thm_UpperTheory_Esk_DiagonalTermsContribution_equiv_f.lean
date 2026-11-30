-- Prove2me | Theorems.hex_4f.hex_aa.Thm_UpperTheory_Esk_DiagonalTermsContribution_equiv_f
-- name    : UpperTheory.Esk.DiagonalTermsContribution.equiv_f
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T00:04:27.526203+00:00
-- url     : https://prove2.me/theorems/4faad6f4-11af-4086-a4a1-250c0262a108
-- title:
--   Diagonal Terms Contribution: equiv f
-- statement:
--   The Diagonal Terms Contribution construction uses the equiv f property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/JacquetLanglands/TorusKernels/DiagonalTermsContributionProof.lean#L102-L115
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/JacquetLanglands/TorusKernels/DiagonalTermsContributionProof.lean#L102-L115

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

theorem UpperTheory.Esk.DiagonalTermsContribution.equiv_f (g0 m : GL (Fin 2) ℝ) (h01 : (g0⁻¹ * m * g0) 0 1 = 0) (h10 : (g0⁻¹ * m * g0) 1 0 = 0) (w : P) :
    fpr g0 (m • w) = m • fpr g0 w := by sorry
