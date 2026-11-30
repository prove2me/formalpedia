-- Prove2me | Theorems.hex_d6.hex_32.Thm_N4Code_sum_ite_and_eq_lt
-- name    : N4Code.sum_ite_and_eq_lt
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T01:07:06.340182+00:00
-- url     : https://prove2.me/theorems/d632992e-1712-5b36-86d4-f77cd845c61f
-- title:
--   N4 Code: sum ite and eq lt
-- statement:
--   The same indicator identity with an additional hypothesis `P` that is
--   independent of the summed index.
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/ClassI.lean#L1133-L1145
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/ClassI.lean#L1133-L1145

import Definitions.hex_93.hex_c8.Def_N4Code_Reduction
import Definitions.hex_80.hex_22.Def_N4Code_Linear
import Definitions.hex_be.hex_f8.Def_N4Code_ClassI
set_option autoImplicit true
open N4Code
open scoped BigOperators
set_option maxHeartbeats 4000000
set_option maxRecDepth 1000000

theorem N4Code.sum_ite_and_eq_lt {d B : ℕ} (P : Prop) [Decidable P] (X : ℕ) (hd : 1 ≤ d) :
    (∑ i ∈ Finset.Icc 0 (d - 1), if P ∧ X = i then B else 0) =
      if P ∧ X < d then B else 0 := by sorry
