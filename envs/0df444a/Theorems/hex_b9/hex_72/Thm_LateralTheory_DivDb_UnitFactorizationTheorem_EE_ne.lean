-- Prove2me | Theorems.hex_b9.hex_72.Thm_LateralTheory_DivDb_UnitFactorizationTheorem_EE_ne
-- name    : LateralTheory.DivDb.UnitFactorizationTheorem.EE_ne
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T19:14:02.888249+00:00
-- url     : https://prove2.me/theorems/b972eaab-bf90-4787-a771-2edbf00a53bf
-- title:
--   Unit Factorization Theorem: EE ne
-- statement:
--   The Unit Factorization Theorem construction uses the EE ne property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/DivisorCycles/UnitFactorizationTheorem.lean#L196-L198
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/DivisorCycles/UnitFactorizationTheorem.lean#L196-L198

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
variable {p : Fin n → Mat C N} {A : Subalgebra C (Mat C N)} {E : Fin n → Fin n → Mat C N} {r : Fin n}

theorem LateralTheory.DivDb.UnitFactorizationTheorem.EE_ne (hp : Sys p) (hE : MUnits A p E) (i : {j // j ∈ Bk E r}) {j k : {j // j ∈ Bk E r}}
    (l : {j // j ∈ Bk E r}) (hjk : j ≠ k) : E i j * E k l = 0 := by sorry
