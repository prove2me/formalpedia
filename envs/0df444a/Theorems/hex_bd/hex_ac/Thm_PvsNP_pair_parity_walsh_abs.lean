-- Prove2me | Theorems.hex_bd.hex_ac.Thm_PvsNP_pair_parity_walsh_abs
-- name    : PvsNP.pair_parity_walsh_abs
-- status  : Proved
-- author  : @Jie Luo
-- created : 2026-11-28T02:17:32.665591+00:00
-- url     : https://prove2.me/theorems/bdac173b-c0cb-4558-90dc-8015e0439c52
-- title:
--   Pairwise AND parity has a flat Walsh spectrum
-- statement:
--   For any finite index set of bit pairs and any Boolean Walsh mode, the absolute unnormalized Walsh coefficient of the parity of their ANDs equals two to the number of pairs.
-- source:
--   Exact Fourier calculation for a constant-state scanner.

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Int.Basic
import Mathlib.Tactic.NormNum

set_option autoImplicit false

theorem PvsNP.pair_parity_walsh_abs {Pair : Type} [Fintype Pair] [DecidableEq Pair]
    (mode : Pair → Bool × Bool) :
    |∑ word : Pair → Bool × Bool,
      ∏ i, (if xor (xor ((word i).1 && (word i).2) ((mode i).1 && (word i).1))
          ((mode i).2 && (word i).2) then -1 else (1 : ℤ))| =
      2 ^ Fintype.card Pair := by sorry
