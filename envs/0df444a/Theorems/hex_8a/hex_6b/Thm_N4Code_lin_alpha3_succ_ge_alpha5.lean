-- Prove2me | Theorems.hex_8a.hex_6b.Thm_N4Code_lin_alpha3_succ_ge_alpha5
-- name    : N4Code.lin_alpha3_succ_ge_alpha5
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:19:43.608937+00:00
-- url     : https://prove2.me/theorems/8a6b4a6a-c62b-5b6e-bdcb-04a6fbbe11b1
-- title:
--   N4 Code: lin alpha3 succ ge alpha5
-- statement:
--   Case 3, strict sub-case, in range `m ≤ d ≤ n5+m−1`: the closed forms of
--   eq. cli3 and eq. cli2 are compared termwise with `lemma:cli1` (Lemma 28)
--   (`choose_product_inequality`), giving `α³(d+1) ≥ α⁵(d)`.
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Linear.lean#L5398-L5526
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Linear.lean#L5398-L5526

import Definitions.hex_f8.hex_c5.Def_N4Code_Compare
import Definitions.hex_ec.hex_41.Def_N4Code_ZeroColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_80.hex_22.Def_N4Code_Linear
set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
set_option maxHeartbeats 800000
set_option maxHeartbeats 800000

theorem N4Code.lin_alpha3_succ_ge_alpha5 {n3 n5 n6 d k m : ℕ} (hn3 : 0 < n3)
    (hpar : Even (n5 + n6)) (hk : n5 + n6 = 2 * k) (hm : n3 + n6 = 2 * m + 1)
    (hge : m ≤ d) (hn56 : n5 ≤ n6) (hn53 : n5 ≤ n3)
    (hln : d ≤ n5 + m - 1) (hn5 : 0 < n5) (hgt : n5 + 1 < n3)
    (hpar35 : Even (n3 - 1) ↔ Even n5) :
    linAlpha3 (linearCode n3 n5 n6) ⟨0, by omega⟩ (d + 1) ≥
      linAlpha5 (linearCode n3 n5 n6) ⟨0, by omega⟩ d := by sorry
