-- Prove2me | Theorems.hex_90.hex_36.Thm_UpperTheory_root_ne_zero
-- name    : UpperTheory.root_ne_zero
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-23T10:09:03.522309+00:00
-- url     : https://prove2.me/theorems/9036e197-3752-4aff-919c-0f9f46f2eee6
-- title:
--   Upper Theory: root ne zero
-- statement:
--   The Upper Theory construction uses the root ne zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/WeightCongruences/ProdNegOneZpow.lean#L13-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/WeightCongruences/ProdNegOneZpow.lean#L13-L17

import Mathlib
import Definitions.hex_c3.hex_3e.Def_Development_AutomorphicArithmetic_WeightCongruences_ProdNegOneZpow
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open UpperTheory
variable {E K K' : Type} [Field E] [Field K] [Field K'] {ι ι' : Type} [Fintype ι] [Fintype ι']

theorem UpperTheory.root_ne_zero {z : E} (hz : ∃ m : ℕ, 0 < m ∧ z ^ m = 1) : z ≠ 0 := by sorry
