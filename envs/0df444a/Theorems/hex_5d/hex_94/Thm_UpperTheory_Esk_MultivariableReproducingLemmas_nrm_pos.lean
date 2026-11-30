-- Prove2me | Theorems.hex_5d.hex_94.Thm_UpperTheory_Esk_MultivariableReproducingLemmas_nrm_pos
-- name    : UpperTheory.Esk.MultivariableReproducingLemmas.nrm_pos
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T11:30:23.014478+00:00
-- url     : https://prove2.me/theorems/5d9427ca-3009-4974-8e18-9d1b46551dda
-- title:
--   Multivariable Reproducing Lemmas: nrm pos
-- statement:
--   The Multivariable Reproducing Lemmas construction uses the nrm pos property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/JacquetLanglands/TorusKernels/MultivariableReproducingFormulaProof.lean#L16-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/JacquetLanglands/TorusKernels/MultivariableReproducingFormulaProof.lean#L16-L17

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

theorem UpperTheory.Esk.MultivariableReproducingLemmas.nrm_pos {I : Type} [Fintype I] (k : I → ℕ) (z : X I) : 0 < nrm k z := by sorry
