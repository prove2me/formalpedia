-- Prove2me | Theorems.hex_8d.hex_c9.Thm_LateralTheory_DivDb_UnitFactorizationTheorem_mem_Bk
-- name    : LateralTheory.DivDb.UnitFactorizationTheorem.mem_Bk
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T19:06:33.072993+00:00
-- url     : https://prove2.me/theorems/8dc9a9f2-34e5-54ae-a73c-ac196f2c74a0
-- title:
--   Unit Factorization Theorem: mem Bk
-- statement:
--   The Unit Factorization Theorem construction uses the mem Bk property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/DivisorCycles/UnitFactorizationTheorem.lean#L164-L164
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/DivisorCycles/UnitFactorizationTheorem.lean#L164-L164

import Definitions.hex_42.hex_24.Def_Development_EtaleCohomology_DivisorCycles_CycleCount
import Definitions.hex_22.hex_a3.Def_Development_EtaleCohomology_DivisorCycles_UnitFactorizationTheorem
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
open LateralTheory LateralTheory.DivDb LateralTheory.DivDb.UnitFactorizationTheorem
open LateralTheory.DivDb
variable {C : Type} [Field C] {N n : ℕ}
variable {p : Fin n → Mat C N} {A : Subalgebra C (Mat C N)} {E : Fin n → Fin n → Mat C N}

theorem LateralTheory.DivDb.UnitFactorizationTheorem.mem_Bk {r j : Fin n} : j ∈ Bk E r ↔ E r j ≠ 0 := by sorry
