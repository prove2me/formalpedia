-- Prove2me | Theorems.hex_9d.hex_a4.Thm_UpperTheory_Esk_RadialIntegralLemmas_dualNumber_unit_mul_decomposition
-- name    : UpperTheory.Esk.RadialIntegralLemmas.dualNumber_unit_mul_decomposition
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T13:46:37.305273+00:00
-- url     : https://prove2.me/theorems/9da474c9-b5a1-5ad5-aa3b-8cc3bae9b2f4
-- title:
--   Radial Integral Lemmas: dual Number unit mul decomposition
-- statement:
--   The Radial Integral Lemmas construction uses the dual Number unit mul decomposition property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/JacquetLanglands/TorusKernels/DualNumberUnitMulDecomposition.lean#L210-L275
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/JacquetLanglands/TorusKernels/DualNumberUnitMulDecomposition.lean#L210-L275

import Definitions.hex_88.hex_52.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_ConjNeOne
import Definitions.hex_6f.hex_85.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_RadialIntegralUnitCircleEq
import Definitions.hex_da.hex_6e.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_ExistsFix
import Definitions.hex_3f.hex_73.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_DualNumberUnitMulDecomposition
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
open UpperTheory UpperTheory.Esk UpperTheory.Esk.RadialIntegralLemmas
open UpperTheory.Esk

theorem UpperTheory.Esk.RadialIntegralLemmas.dualNumber_unit_mul_decomposition (k : ℕ) (hk : 2 ≤ k) (a b : ℝ) (hb : b ≠ 0) :
    eta a b ^ k / (1 - eta a b ^ 2) + eta a (-b) ^ k / (1 - eta a (-b) ^ 2) =
      -((ch (2 * a) (a ^ 2 + b ^ 2) (k - 1) * (a ^ 2 + b ^ 2) ^ (1 - (k : ℝ) / 2) : ℝ) : ℂ) := by sorry
