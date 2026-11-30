-- Prove2me | Theorems.hex_ac.hex_08.Thm_BN_CP_Pair_mem_offDiagLt
-- name    : BN.CP.Pair.mem_offDiagLt
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T16:03:38.479095+00:00
-- url     : https://prove2.me/theorems/ac08dcfe-9b2c-5b5b-9683-07868efe51fd
-- title:
--   Pair: mem off Diag Lt
-- statement:
--   The Pair construction uses the mem off Diag Lt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/CP/Pair.lean#L260-L266
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/CP/Pair.lean#L260-L266

import Definitions.hex_a7.hex_b2.Def_BN_CP_Basic
import Definitions.hex_1d.hex_37.Def_BN_Basic_Inner
import Mathlib.Data.Finset.Prod
import Definitions.hex_c3.hex_02.Def_BN_CP_Pair
set_option autoImplicit true
open Matrix
open BN
variable {n : Type*} [Fintype n] [DecidableEq n]
set_option linter.unusedSectionVars false
variable [LinearOrder n]

theorem BN.CP.Pair.mem_offDiagLt {i j : n} : (i, j) ∈ offDiagLt ↔ i < j := by sorry

alias «BN».«mem_offDiagLt» := BN.CP.Pair.mem_offDiagLt
