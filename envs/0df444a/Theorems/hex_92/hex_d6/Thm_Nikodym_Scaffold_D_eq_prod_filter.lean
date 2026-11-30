-- Prove2me | Theorems.hex_92.hex_d6.Thm_Nikodym_Scaffold_D_eq_prod_filter
-- name    : Nikodym.Scaffold.D_eq_prod_filter
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:58:24.164168+00:00
-- url     : https://prove2.me/theorems/92d65118-a20e-555b-a25e-49667f8aa365
-- title:
--   Scaffold: D eq prod filter
-- statement:
--   Blueprint D01: `D` as a product over the filter `{j | j < i}`.
--
--   Source: https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/Construction/Digits.lean#L105-L106
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/Construction/Digits.lean#L105-L106

import Definitions.hex_f1.hex_e1.Def_Nikodym_Construction_Scaffold
import Definitions.hex_a0.hex_e8.Def_Nikodym_Construction_Digits
set_option autoImplicit true
open Nikodym
open Nikodym.Scaffold
variable {k : ℕ}

theorem Nikodym.Scaffold.D_eq_prod_filter (Q : Fin k → ℕ) (i : Fin k) :
    D Q i = ∏ j ∈ Finset.univ.filter (· < i), Q j := by sorry
