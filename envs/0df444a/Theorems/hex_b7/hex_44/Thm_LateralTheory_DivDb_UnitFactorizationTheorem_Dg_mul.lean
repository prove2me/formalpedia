-- Prove2me | Theorems.hex_b7.hex_44.Thm_LateralTheory_DivDb_UnitFactorizationTheorem_Dg_mul
-- name    : LateralTheory.DivDb.UnitFactorizationTheorem.Dg_mul
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T19:06:33.416128+00:00
-- url     : https://prove2.me/theorems/b7445f14-91b8-5340-aa79-d852875d0dd7
-- title:
--   Unit Factorization Theorem: Dg mul
-- statement:
--   The Unit Factorization Theorem construction uses the Dg mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/DivisorCycles/UnitFactorizationTheorem.lean#L36-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/DivisorCycles/UnitFactorizationTheorem.lean#L36-L39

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
variable {p : Fin n → Mat C N}

theorem LateralTheory.DivDb.UnitFactorizationTheorem.Dg_mul (hp : Sys p) (a b : Fin n → C) : Dg p a * Dg p b = Dg p (a * b) := by sorry
