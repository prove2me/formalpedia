-- Prove2me | Theorems.hex_96.hex_1a.Thm_GlobalTheory_T_isFirstChernClass_of_finiteDimensional_of_forms_have_zeros
-- name    : GlobalTheory.T.isFirstChernClass_of_finiteDimensional_of_forms_have_zeros
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T01:27:56.565806+00:00
-- url     : https://prove2.me/theorems/961ad909-f8e9-4a1f-a79d-ec01ee0b66f9
-- title:
--   T: is First Chern Class of finite Dimensional of forms have zeros
-- statement:
--   The T construction uses the is First Chern Class of finite Dimensional of forms have zeros property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/C1FiniteExtensionLangStatement.lean#L6-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/C1FiniteExtensionLangStatement.lean#L6-L9

import Mathlib
import Definitions.hex_c7.hex_55.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_C1FiniteExtensionLang
import Definitions.hex_05.hex_1d.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsFirstChernClassOfLineBundle
import Definitions.hex_35.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_C1FiniteExtensionLangStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.NeedB Polynomial
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.isFirstChernClass_of_finiteDimensional_of_forms_have_zeros : ∀ (F K : Type) [Field F] [Field K] [Algebra F K] [FiniteDimensional F K],
  (∀ (n r d : ℕ) (f : Fin r → MvPolynomial (Fin n) F), (∀ i, (f i).IsHomogeneous d) → 0 < d → r * d < n →
    ∃ x : Fin n → F, x ≠ 0 ∧ ∀ i, MvPolynomial.eval x (f i) = 0) → IsFirstChernClassOfLineBundle K := by sorry
