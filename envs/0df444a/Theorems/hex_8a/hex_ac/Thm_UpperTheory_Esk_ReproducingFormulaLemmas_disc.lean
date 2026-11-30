-- Prove2me | Theorems.hex_8a.hex_ac.Thm_UpperTheory_Esk_ReproducingFormulaLemmas_disc
-- name    : UpperTheory.Esk.ReproducingFormulaLemmas.disc
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T11:06:56.497817+00:00
-- url     : https://prove2.me/theorems/8aacf417-1da9-44eb-aec0-a45b25dc63e8
-- title:
--   Reproducing Formula Lemmas: disc
-- statement:
--   The Reproducing Formula Lemmas construction uses the disc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/JacquetLanglands/TorusKernels/ExtendMatrixByIdentityAlongIndicesMul.lean#L106-L116
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/JacquetLanglands/TorusKernels/ExtendMatrixByIdentityAlongIndicesMul.lean#L106-L116

import Definitions.hex_b5.hex_8d.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_ComplexMinusRealLineMeasureCoordinates
import Definitions.hex_31.hex_8f.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_ExtendMatrixByIdentityAlongIndicesMul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Real
open scoped ENNReal NNReal ComplexConjugate
open UpperTheory UpperTheory.Esk UpperTheory.Esk.ReproducingFormulaLemmas
open UpperTheory.Esk

theorem UpperTheory.Esk.ReproducingFormulaLemmas.disc (s : ℂ) (hs : ‖s‖ < 1) : (1 - s) ≠ 0 ∧ 0 < (Complex.I * (1 + s) / (1 - s)).im := by sorry
