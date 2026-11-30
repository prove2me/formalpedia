-- Prove2me | Theorems.hex_87.hex_1c.Thm_UpperTheory_Esk_RadialIntegralLemmas_ch_cast
-- name    : UpperTheory.Esk.RadialIntegralLemmas.ch_cast
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T13:46:36.572523+00:00
-- url     : https://prove2.me/theorems/871c2ea0-9514-5ab9-b54b-e22ee0062e42
-- title:
--   Radial Integral Lemmas: ch cast
-- statement:
--   The Radial Integral Lemmas construction uses the ch cast property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/JacquetLanglands/TorusKernels/DualNumberUnitMulDecomposition.lean#L202-L208
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/JacquetLanglands/TorusKernels/DualNumberUnitMulDecomposition.lean#L202-L208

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

theorem UpperTheory.Esk.RadialIntegralLemmas.ch_cast (t d : ℝ) : ∀ n, ((ch t d n : ℝ) : ℂ) = ch (t : ℂ) (d : ℂ) n
  := by sorry
