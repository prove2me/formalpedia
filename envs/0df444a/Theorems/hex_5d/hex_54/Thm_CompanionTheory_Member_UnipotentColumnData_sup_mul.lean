-- Prove2me | Theorems.hex_5d.hex_54.Thm_CompanionTheory_Member_UnipotentColumnData_sup_mul
-- name    : CompanionTheory.Member.UnipotentColumnData.sup_mul
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T04:05:07.14446+00:00
-- url     : https://prove2.me/theorems/5d549e39-3efc-53cc-8099-f37cb067d4d6
-- title:
--   Unipotent Column Data: sup mul
-- statement:
--   The Unipotent Column Data construction uses the sup mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/WhittakerJacquetIdempotentsPropertiesPrimeField.lean#L285-L292
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/WhittakerJacquetIdempotentsPropertiesPrimeField.lean#L285-L292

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

theorem CompanionTheory.Member.UnipotentColumnData.sup_mul {N : ℕ} (n : ℕ) (a b : ℕ → ℕ) (hab : ∀ i, b i = a i + 1) (M M' : Mt g N)
    (hM : IsUniUp M) (hM' : IsUniUp M') :
    ∑ i ∈ Finset.range n, entN (M * M') (a i) (b i) =
      ∑ i ∈ Finset.range n, entN M (a i) (b i) + ∑ i ∈ Finset.range n, entN M' (a i) (b i) := by sorry
