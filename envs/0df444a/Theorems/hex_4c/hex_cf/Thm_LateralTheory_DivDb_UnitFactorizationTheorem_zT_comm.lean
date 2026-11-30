-- Prove2me | Theorems.hex_4c.hex_cf.Thm_LateralTheory_DivDb_UnitFactorizationTheorem_zT_comm
-- name    : LateralTheory.DivDb.UnitFactorizationTheorem.zT_comm
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T19:06:29.126421+00:00
-- url     : https://prove2.me/theorems/4ccf082e-8419-5fe8-ade6-2a53b5746336
-- title:
--   Unit Factorization Theorem: z T comm
-- statement:
--   The Unit Factorization Theorem construction uses the z T comm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/DivisorCycles/UnitFactorizationTheorem.lean#L149-L158
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/DivisorCycles/UnitFactorizationTheorem.lean#L149-L158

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

theorem LateralTheory.DivDb.UnitFactorizationTheorem.zT_comm (hp : Sys p) (hE : MUnits A p E) {T : Finset (Fin n)} (hT : Closed E T)
    {a : Mat C N} (ha : a ∈ A) : zT p T * a = a * zT p T := by sorry
