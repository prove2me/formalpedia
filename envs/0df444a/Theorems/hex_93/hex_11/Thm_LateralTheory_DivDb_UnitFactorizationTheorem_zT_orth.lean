-- Prove2me | Theorems.hex_93.hex_11.Thm_LateralTheory_DivDb_UnitFactorizationTheorem_zT_orth
-- name    : LateralTheory.DivDb.UnitFactorizationTheorem.zT_orth
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T19:12:49.816359+00:00
-- url     : https://prove2.me/theorems/93110b70-d3ae-55fa-8209-96d229f32a79
-- title:
--   Unit Factorization Theorem: z T orth
-- statement:
--   The Unit Factorization Theorem construction uses the z T orth property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/DivisorCycles/UnitFactorizationTheorem.lean#L56-L58
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/DivisorCycles/UnitFactorizationTheorem.lean#L56-L58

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

theorem LateralTheory.DivDb.UnitFactorizationTheorem.zT_orth (hp : Sys p) {T T' : Finset (Fin n)} (hd : Disjoint T T') : zT p T * zT p T' = 0 := by sorry
