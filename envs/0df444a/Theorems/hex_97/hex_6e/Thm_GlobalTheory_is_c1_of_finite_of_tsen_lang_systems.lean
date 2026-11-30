-- Prove2me | Theorems.hex_97.hex_6e.Thm_GlobalTheory_is_c1_of_finite_of_tsen_lang_systems
-- name    : GlobalTheory.is_c1_of_finite_of_tsen_lang_systems
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T12:28:48.517382+00:00
-- url     : https://prove2.me/theorems/976e2ae2-ed26-4ab6-866a-f935e46038c7
-- title:
--   Global Theory: is c1 of finite of tsen lang systems
-- statement:
--   The Global Theory construction uses the is c1 of finite of tsen lang systems property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/C1FiniteExtensionLang.lean#L8-L61
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/C1FiniteExtensionLang.lean#L8-L61

import Definitions.hex_05.hex_1d.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsFirstChernClassOfLineBundle
import Definitions.hex_c7.hex_55.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_C1FiniteExtensionLang
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.NeedB Polynomial
open GlobalTheory
open MvPolynomial

theorem GlobalTheory.is_c1_of_finite_of_tsen_lang_systems : ∀ (F K : Type) [Field F] [Field K] [Algebra F K] [FiniteDimensional F K],
  (∀ (n r d : ℕ) (f : Fin r → MvPolynomial (Fin n) F), (∀ i, (f i).IsHomogeneous d) → 0 < d → r * d < n →
    ∃ x : Fin n → F, x ≠ 0 ∧ ∀ i, MvPolynomial.eval x (f i) = 0) → IsFirstChernClassOfLineBundle K := by sorry
