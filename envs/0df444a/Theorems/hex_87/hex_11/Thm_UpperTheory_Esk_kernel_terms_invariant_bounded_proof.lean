-- Prove2me | Theorems.hex_87.hex_11.Thm_UpperTheory_Esk_kernel_terms_invariant_bounded_proof
-- name    : UpperTheory.Esk.kernel_terms_invariant_bounded_proof
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T02:24:35.64019+00:00
-- url     : https://prove2.me/theorems/87110014-19f1-5c8c-a935-394bf0c5f5a1
-- title:
--   Esk: kernel terms invariant bounded proof
-- statement:
--   The Esk construction uses the kernel terms invariant bounded proof property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/JacquetLanglands/TorusKernels/KernelTermsInvariantBoundedProof.lean#L336-L342
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/JacquetLanglands/TorusKernels/KernelTermsInvariantBoundedProof.lean#L336-L342

import Definitions.hex_8a.hex_87.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_MultivariableReproducingFormula
import Definitions.hex_e6.hex_46.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_KernelTermsInvariantBoundedProof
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
open UpperTheory.Esk UpperTheory.Esk.KernelTermsInvariantLemmas

theorem UpperTheory.Esk.kernel_terms_invariant_bounded_proof : UpperTheory.Esk.B1a → UpperTheory.Esk.B1b → UpperTheory.Esk.KernelTermsInvariantBounded := by sorry
