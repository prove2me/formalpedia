-- Prove2me | Theorems.hex_71.hex_a0.Thm_UpperTheory_exists_primitive_odd_dirichletCharacter_two_pow
-- name    : UpperTheory.exists_primitive_odd_dirichletCharacter_two_pow
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T02:31:34.094827+00:00
-- url     : https://prove2.me/theorems/71a0058c-8e21-401c-b04a-3259b344f9af
-- title:
--   Upper Theory: exists primitive odd dirichlet Character two pow
-- statement:
--   The Upper Theory construction uses the exists primitive odd dirichlet Character two pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/SymplecticGSp4/ExistsPrimitiveOddDirichletCharacterTwoPow.lean#L16-L92
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/SymplecticGSp4/ExistsPrimitiveOddDirichletCharacterTwoPow.lean#L16-L92

import Mathlib
import Definitions.hex_e2.hex_02.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_SymplecticGSp4_ExistsPrimitiveOddDirichletCharacterTwoPow
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

theorem UpperTheory.exists_primitive_odd_dirichletCharacter_two_pow :
    ∀ (O : Type) [CommRing O] [IsDomain O] (n : ℕ), 3 ≤ n → HasEnoughRootsOfUnity O (2 ^ n) → ∃ ξ : DirichletCharacter O (2 ^ n), ξ.IsPrimitive ∧ ξ (-1) = -1 := by sorry
