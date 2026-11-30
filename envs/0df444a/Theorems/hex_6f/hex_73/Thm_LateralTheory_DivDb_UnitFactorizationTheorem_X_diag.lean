-- Prove2me | Theorems.hex_6f.hex_73.Thm_LateralTheory_DivDb_UnitFactorizationTheorem_X_diag
-- name    : LateralTheory.DivDb.UnitFactorizationTheorem.X_diag
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T19:12:54.028321+00:00
-- url     : https://prove2.me/theorems/6f73299f-55ad-54ad-b915-6bfd7b48774e
-- title:
--   Unit Factorization Theorem: X diag
-- statement:
--   The Unit Factorization Theorem construction uses the X diag property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/DivisorCycles/UnitFactorizationTheorem.lean#L229-L231
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/DivisorCycles/UnitFactorizationTheorem.lean#L229-L231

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

theorem LateralTheory.DivDb.UnitFactorizationTheorem.X_diag (hE : MUnits A p E) (D : {j // j ∈ Bk E r} → C) :
    X E r (Matrix.diagonal D) = ∑ i : {j // j ∈ Bk E r}, D i • p i := by sorry
