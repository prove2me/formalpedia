-- Prove2me | Theorems.hex_5a.hex_46.Thm_UpperTheory_Esk_RadialIntegralLemmas_F_conj
-- name    : UpperTheory.Esk.RadialIntegralLemmas.F_conj
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T13:46:17.994868+00:00
-- url     : https://prove2.me/theorems/5a469d2b-1b7e-4920-b4ca-7e3bb950463d
-- title:
--   Radial Integral Lemmas: F conj
-- statement:
--   The Radial Integral Lemmas construction uses the F conj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/JacquetLanglands/TorusKernels/DualNumberUnitMulDecomposition.lean#L13-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/JacquetLanglands/TorusKernels/DualNumberUnitMulDecomposition.lean#L13-L29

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

theorem UpperTheory.Esk.RadialIntegralLemmas.F_conj (h2 : B1b) (k : ℕ) (g h : GL (Fin 2) ℝ) (z : P) :
    F k (h⁻¹ * g * h) z = F k g (h • z) := by sorry
