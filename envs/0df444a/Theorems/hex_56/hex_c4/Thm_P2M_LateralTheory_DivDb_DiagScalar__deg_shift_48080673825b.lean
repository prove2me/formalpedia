-- Prove2me | Theorems.hex_56.hex_c4.Thm_P2M_LateralTheory_DivDb_DiagScalar__deg_shift_48080673825b
-- name    : P2M_LateralTheory_DivDb_DiagScalar__deg_shift_48080673825b
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T18:49:30.174318+00:00
-- url     : https://prove2.me/theorems/56c4be44-d2b8-5e62-9e9f-64a2129d983b
-- title:
--   P2 M Lateral Theory Div Db Diag Scalar  deg shift 48080673825b: P2 M Lateral Theory Div Db Diag Scalar  deg shift 48080673825b
-- statement:
--   The P2 M Lateral Theory Div Db Diag Scalar  deg shift 48080673825b construction uses the P2 M Lateral Theory Div Db Diag Scalar  deg shift 48080673825b property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/DivisorCycles/DiagScalar2.lean#L44-L50
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/DivisorCycles/DiagScalar2.lean#L44-L50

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

theorem P2M_LateralTheory_DivDb_DiagScalar__deg_shift_48080673825b (x : Mat C N) (c : C) (h : Deg n x) : Deg n (x + algebraMap C (Mat C N) c) := by sorry

alias «LateralTheory».«DivDb».«DiagScalar₂».«deg_shift» := P2M_LateralTheory_DivDb_DiagScalar__deg_shift_48080673825b
