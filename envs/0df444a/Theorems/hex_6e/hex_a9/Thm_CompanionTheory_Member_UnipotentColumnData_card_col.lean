-- Prove2me | Theorems.hex_6e.hex_a9.Thm_CompanionTheory_Member_UnipotentColumnData_card_col
-- name    : CompanionTheory.Member.UnipotentColumnData.card_col
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T18:20:30.131808+00:00
-- url     : https://prove2.me/theorems/6ea93e70-cef7-5e6c-ba8a-d7e6142e97d3
-- title:
--   Unipotent Column Data: card col
-- statement:
--   The Unipotent Column Data construction uses the card col property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/WhittakerJacquetIdempotentsPropertiesPrimeField.lean#L222-L283
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/WhittakerJacquetIdempotentsPropertiesPrimeField.lean#L222-L283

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

theorem CompanionTheory.Member.UnipotentColumnData.card_col {N : ℕ} (s k : ℕ) (hc : s + k < N) (P : Mt g N → Prop)
    (hP : ∀ M, P M ↔ IsUniUp M ∧ ∀ a, s ≤ a → a < s + k → entN M a (s + k) = 0) :
    (((Finset.univ.filter fun u : Gn g N => P (u : Mt g N)).card : ℂ))⁻¹ =
      (g : ℂ) ^ k * ((g : ℂ) ^ (N * (N - 1) / 2))⁻¹ := by sorry
