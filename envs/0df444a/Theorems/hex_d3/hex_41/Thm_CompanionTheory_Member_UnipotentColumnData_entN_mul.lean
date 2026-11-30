-- Prove2me | Theorems.hex_d3.hex_41.Thm_CompanionTheory_Member_UnipotentColumnData_entN_mul
-- name    : CompanionTheory.Member.UnipotentColumnData.entN_mul
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T18:05:19.442667+00:00
-- url     : https://prove2.me/theorems/d34176f6-6481-5bb2-b523-eed04a5eb49d
-- title:
--   Unipotent Column Data: ent N mul
-- statement:
--   The Unipotent Column Data construction uses the ent N mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/WhittakerJacquetIdempotentsPropertiesPrimeField.lean#L13-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/WhittakerJacquetIdempotentsPropertiesPrimeField.lean#L13-L39

import Mathlib
import Definitions.hex_65.hex_c4.Def_Formalism_SharpRestriction_LevelLetterCocycles_ArithmeticCylinders
import Definitions.hex_1e.hex_0b.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_LabelDatum
import Definitions.hex_12.hex_71.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WhittakerJacquetIdempotentsPropertiesPrimeField
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.GLq Formalism.MainNotions.ArithmeticCylinders Polynomial
open scoped Classical
open CompanionTheory CompanionTheory.Member CompanionTheory.Member.UnipotentColumnData
variable {g : ℕ} [Fact g.Prime]

theorem CompanionTheory.Member.UnipotentColumnData.entN_mul {N : ℕ} (M M' : Mt g N) (hM : IsUniUp M) (hM' : IsUniUp M') (i j : ℕ) (hij : i < j)
    (h : ∀ b, i < b → b < j → entN M' b j = 0) :
    entN (M * M') i j = entN M i j + entN M' i j := by sorry
