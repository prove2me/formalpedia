-- Prove2me | Theorems.hex_b3.hex_a6.Thm_N4Code_linAlpha5_closed
-- name    : N4Code.linAlpha5_closed
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:06:31.14133+00:00
-- url     : https://prove2.me/theorems/b3a60ef8-70f7-4f9d-b1cb-b529a6950daf
-- title:
--   N4 Code: lin Alpha5 closed
-- statement:
--   Closed form of α⁵(d) for the linear 3 → 5 change (paper eq. cli2).
--   With the case-3 parity `n5+n6 = 2k`, `n3+n6 = 2m+1`, `n5 ≤ min n3 n6` and
--   `m ≤ d ≤ n5+m−1`, the summation range for `w̃₃ = w3 + k − m` is
--   `d+1−m ≤ w̃₃ ≤ n5+m−d−1`; the `C(n3−1, w̃₃+m−k)` index is the paper's
--   `w̃₃ − (n5−n3+1)/2`.
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Linear.lean#L4160-L4331
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Linear.lean#L4160-L4331

import Definitions.hex_f8.hex_c5.Def_N4Code_Compare
import Definitions.hex_ec.hex_41.Def_N4Code_ZeroColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_80.hex_22.Def_N4Code_Linear
set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000

theorem N4Code.linAlpha5_closed {n3 n5 n6 d k m : ℕ} (hn3 : 0 < n3)
    (hpar : Even (n5 + n6)) (hk : n5 + n6 = 2 * k) (hm : n3 + n6 = 2 * m + 1)
    (hge : m ≤ d) (hn56 : n5 ≤ n6) (hn53 : n5 ≤ n3)
    (hln : d ≤ n5 + m - 1) :
    linAlpha5 (linearCode n3 n5 n6) ⟨0, by omega⟩ d =
      2 * (∑ w3t ∈ Finset.Icc (d + 1 - m) (n5 + m - (d + 1)),
        Nat.choose (n3 - 1) (w3t + m - k) *
          (Nat.choose n5 (d - m) * Nat.choose n6 (k - w3t))) := by sorry
