-- Prove2me | Theorems.hex_79.hex_7a.Thm_GlobalTheory_T_isField_and_pthRoots_of_localAlg_frobenius_fixed
-- name    : GlobalTheory.T.isField_and_pthRoots_of_localAlg_frobenius_fixed
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T01:27:42.754456+00:00
-- url     : https://prove2.me/theorems/797a92d1-8644-4479-bd08-a972861ba734
-- title:
--   T: is Field and pth Roots of local Alg frobenius fixed
-- statement:
--   The T construction uses the is Field and pth Roots of local Alg frobenius fixed property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/IsFieldAndPthRootsOfLocalAlgFrobeniusFixedStatement.lean#L5-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/IsFieldAndPthRootsOfLocalAlgFrobeniusFixedStatement.lean#L5-L8

import Mathlib
import Definitions.hex_f7.hex_13.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsFieldAndPthRootsOfLocalAlgFrobeniusFixed
import Mathlib
import Definitions.hex_62.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsFieldAndPthRootsOfLocalAlgFrobeniusFixedStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

set_option maxHeartbeats 1000000

theorem GlobalTheory.T.isField_and_pthRoots_of_localAlg_frobenius_fixed : ∀ (p : ℕ) [Fact p.Prime] (k A : Type) [Field k] [CharP k p] [CommRing A] [Algebra k A] [IsLocalRing A]
  (T : Finset A) (f : ℕ), 0 < f → Algebra.adjoin k (T : Set A) = ⊤ → (∀ t ∈ T, t ^ p ^ f = t) →
  IsField A ∧ ∀ (y : A) (a : k), y ^ p = algebraMap k A a → ∃ b : k, y = algebraMap k A b := by sorry
