-- Prove2me | Theorems.hex_b9.hex_b4.Thm_UpperTheory_Esk_MultivariableReproducingLemmas_Kap_nonneg
-- name    : UpperTheory.Esk.MultivariableReproducingLemmas.Kap_nonneg
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T00:07:05.554875+00:00
-- url     : https://prove2.me/theorems/b9b425ee-d3c0-4984-a5a8-e30dddaa663c
-- title:
--   Multivariable Reproducing Lemmas: Kap nonneg
-- statement:
--   The Multivariable Reproducing Lemmas construction uses the Kap nonneg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/JacquetLanglands/TorusKernels/MultivariableReproducingFormulaProof.lean#L19-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/JacquetLanglands/TorusKernels/MultivariableReproducingFormulaProof.lean#L19-L20

import Definitions.hex_8a.hex_87.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_MultivariableReproducingFormula
import Definitions.hex_7d.hex_df.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_MultivariableReproducingFormulaProof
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
open scoped ENNReal NNReal ComplexConjugate
open UpperTheory UpperTheory.Esk UpperTheory.Esk.MultivariableReproducingLemmas

theorem UpperTheory.Esk.MultivariableReproducingLemmas.Kap_nonneg {I : Type} [Fintype I] (k : I → ℕ) (z w : X I) : 0 ≤ Kap k z w := by sorry
