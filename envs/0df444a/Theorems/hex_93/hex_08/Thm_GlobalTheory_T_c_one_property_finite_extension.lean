-- Prove2me | Theorems.hex_93.hex_08.Thm_GlobalTheory_T_c_one_property_finite_extension
-- name    : GlobalTheory.T.c_one_property_finite_extension
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T01:15:42.929048+00:00
-- url     : https://prove2.me/theorems/9308f332-f304-465e-830e-716efe92163e
-- title:
--   T: c one property finite extension
-- statement:
--   The T construction uses the c one property finite extension property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/COnePropertyFiniteExtensionStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/COnePropertyFiniteExtensionStatement.lean#L6-L7

import Mathlib
import Definitions.hex_b3.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_COnePropertyFiniteExtension
import Mathlib
import Definitions.hex_35.hex_18.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_COnePropertyFiniteExtensionStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.c_one_property_finite_extension : ∀ (K L : Type) [Field K] [Field L] [Algebra K L] [FiniteDimensional K L], (∀ (n d : ℕ) (f : MvPolynomial (Fin n) K), f.IsHomogeneous d → 0 < d → d < n → ∃ x : Fin n → K, x ≠ 0 ∧ MvPolynomial.eval x f = 0) → (∀ (n d : ℕ) (f : MvPolynomial (Fin n) L), f.IsHomogeneous d → 0 < d → d < n → ∃ x : Fin n → L, x ≠ 0 ∧ MvPolynomial.eval x f = 0) := by sorry
