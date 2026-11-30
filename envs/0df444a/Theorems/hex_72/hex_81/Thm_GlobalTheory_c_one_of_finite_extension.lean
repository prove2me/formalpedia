-- Prove2me | Theorems.hex_72.hex_81.Thm_GlobalTheory_c_one_of_finite_extension
-- name    : GlobalTheory.c_one_of_finite_extension
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T12:32:14.395618+00:00
-- url     : https://prove2.me/theorems/7281c21b-a172-5a13-964e-323ec3b9e769
-- title:
--   Global Theory: c one of finite extension
-- statement:
--   The Global Theory construction uses the c one of finite extension property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/COnePropertyFiniteExtension.lean#L7-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/COnePropertyFiniteExtension.lean#L7-L35

import Mathlib
import Definitions.hex_fc.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormCompHomogeneousIsHomogeneousStatement
import Definitions.hex_b3.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_COnePropertyFiniteExtension
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing
open GlobalTheory

theorem GlobalTheory.c_one_of_finite_extension : ∀ (K L : Type) [Field K] [Field L] [Algebra K L] [FiniteDimensional K L], (∀ (n d : ℕ) (f : MvPolynomial (Fin n) K), f.IsHomogeneous d → 0 < d → d < n → ∃ x : Fin n → K, x ≠ 0 ∧ MvPolynomial.eval x f = 0) → (∀ (n d : ℕ) (f : MvPolynomial (Fin n) L), f.IsHomogeneous d → 0 < d → d < n → ∃ x : Fin n → L, x ≠ 0 ∧ MvPolynomial.eval x f = 0) := by sorry
