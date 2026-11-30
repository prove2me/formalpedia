-- Prove2me | Theorems.hex_d6.hex_d5.Thm_UpperTheory_V_AlgebraTools_tri_prod_zero
-- name    : UpperTheory.V.AlgebraTools.tri_prod_zero
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T02:28:16.039815+00:00
-- url     : https://prove2.me/theorems/d6d5c4ec-c7b4-5bdc-a3a1-0cdd20b03c61
-- title:
--   Algebra Tools: tri prod zero
-- statement:
--   The Algebra Tools construction uses the tri prod zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AlgebraTools/TriProdZero.lean#L5-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AlgebraTools/TriProdZero.lean#L5-L33

import Mathlib
import Definitions.hex_b2.hex_c8.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_TriProdZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial Matrix IsLocalRing TensorProduct

theorem UpperTheory.V.AlgebraTools.tri_prod_zero :
    ∀ {R : Type} [CommRing R] {n : ℕ} (u : Fin n → Matrix (Fin n) (Fin n) R), (∀ k i j, j < i → u k i j = 0) → (∀ k, u k k k = 0) → (List.ofFn u).prod = 0 := by sorry
