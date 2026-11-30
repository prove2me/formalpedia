-- Prove2me | Theorems.hex_da.hex_12.Thm_GlobalTheory_exists_pow_eq_span_singleton_of_intCast_mem
-- name    : GlobalTheory.exists_pow_eq_span_singleton_of_intCast_mem
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T12:25:47.997672+00:00
-- url     : https://prove2.me/theorems/da1284f2-9d9a-5885-affc-7a6ee1c81cc8
-- title:
--   Global Theory: exists pow eq span singleton of int Cast mem
-- statement:
--   The Global Theory construction uses the exists pow eq span singleton of int Cast mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ClassGroupTorsionPrincipalPower.lean#L47-L78
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ClassGroupTorsionPrincipalPower.lean#L47-L78

import Mathlib
import Definitions.hex_19.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ClassGroupTorsionPrincipalPower
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory
open Submodule

theorem GlobalTheory.exists_pow_eq_span_singleton_of_intCast_mem : ∀ (A K : Type) [CommRing A] [IsDomain A] [Module.Finite ℤ A]
    [Field K] [Algebra A K] [IsFractionRing A K] (M : ℤ), M ≠ 0 →
    (∀ I J : Submodule A K, I * J = 1 →
      ∃ x : K, x ≠ 0 ∧ Submodule.span A {x} * I ≤ 1 ∧ (M : K) ∈ Submodule.span A {x} * I) →
    ∀ I J : Submodule A K, I * J = 1 → ∃ e : ℕ, 0 < e ∧ ∃ x : K, I ^ e = Submodule.span A {x} := by sorry
