-- Prove2me | Theorems.hex_b8.hex_3c.Thm_P2M_LateralTheory_DivDb_DiagScalar__mul_p_a74bd780b295
-- name    : P2M_LateralTheory_DivDb_DiagScalar__mul_p_a74bd780b295
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T18:49:26.719285+00:00
-- url     : https://prove2.me/theorems/b83cb881-ec8c-5dfe-b0a8-7c4faac3cd72
-- title:
--   P2 M Lateral Theory Div Db Diag Scalar  mul p a74bd780b295: P2 M Lateral Theory Div Db Diag Scalar  mul p a74bd780b295
-- statement:
--   The P2 M Lateral Theory Div Db Diag Scalar  mul p a74bd780b295 construction uses the P2 M Lateral Theory Div Db Diag Scalar  mul p a74bd780b295 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/DivisorCycles/DiagScalar2.lean#L9-L14
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/DivisorCycles/DiagScalar2.lean#L9-L14

import Definitions.hex_42.hex_24.Def_Development_EtaleCohomology_DivisorCycles_CycleCount
import Definitions.hex_6f.hex_d4.Def_Development_EtaleCohomology_DivisorCycles_DiagScalar2
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix PositivityTheory.AutomorphicGaloisHodgeTate.Div
open LateralTheory LateralTheory.DivDb LateralTheory.DivDb.DiagScalar₂
open LateralTheory.DivDb
variable {C : Type} [Field C] {N n : ℕ}

theorem P2M_LateralTheory_DivDb_DiagScalar__mul_p_a74bd780b295 (p : Fin n → Mat C N) (hp : Sys p) (e : Fin n → C) (j : Fin n) :
    (∑ i, e i • p i) * p j = e j • p j := by sorry

alias «LateralTheory».«DivDb».«DiagScalar₂».«mul_p» := P2M_LateralTheory_DivDb_DiagScalar__mul_p_a74bd780b295
