-- Prove2me | Theorems.hex_d4.hex_48.Thm_CompanionTheory_Member_UnipotentColumnData_entN_one
-- name    : CompanionTheory.Member.UnipotentColumnData.entN_one
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T18:46:58.295536+00:00
-- url     : https://prove2.me/theorems/d44876cc-e359-5819-b171-b09e8c7b44f6
-- title:
--   Unipotent Column Data: ent N one
-- statement:
--   The Unipotent Column Data construction uses the ent N one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/WhittakerJacquetIdempotentsPropertiesPrimeField.lean#L67-L74
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/WhittakerJacquetIdempotentsPropertiesPrimeField.lean#L67-L74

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

theorem CompanionTheory.Member.UnipotentColumnData.entN_one {N : ℕ} (i j : ℕ) (h : i < j) : entN (1 : Mt g N) i j = 0 := by sorry
