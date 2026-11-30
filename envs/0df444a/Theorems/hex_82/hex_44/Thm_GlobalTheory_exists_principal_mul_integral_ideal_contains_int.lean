-- Prove2me | Theorems.hex_82.hex_44.Thm_GlobalTheory_exists_principal_mul_integral_ideal_contains_int
-- name    : GlobalTheory.exists_principal_mul_integral_ideal_contains_int
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T12:25:49.558172+00:00
-- url     : https://prove2.me/theorems/8244ca42-95e6-54e4-bae6-7a08a8ba11b3
-- title:
--   Global Theory: exists principal mul integral ideal contains int
-- statement:
--   The Global Theory construction uses the exists principal mul integral ideal contains int property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FractionalIdealInverseBoundedIndex.lean#L26-L101
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FractionalIdealInverseBoundedIndex.lean#L26-L101

import Mathlib
import Definitions.hex_dd.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FractionalIdealInverseBoundedIndex
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped nonZeroDivisors
open GlobalTheory

theorem GlobalTheory.exists_principal_mul_integral_ideal_contains_int :
    ∀ (A K : Type) [CommRing A] [IsDomain A] [CharZero A] [Module.Finite ℤ A]
    [Field K] [Algebra A K] [IsFractionRing A K],
    ∃ M : ℤ, M ≠ 0 ∧ ∀ I J : Submodule A K, I * J = 1 →
      ∃ x : K, x ≠ 0 ∧ Submodule.span A {x} * I ≤ 1 ∧ (M : K) ∈ Submodule.span A {x} * I := by sorry
