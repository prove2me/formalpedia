-- Prove2me | Theorems.hex_59.hex_f9.Thm_Nikodym_Scaffold_D_succ_eq_mul
-- name    : Nikodym.Scaffold.D_succ_eq_mul
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:58:32.285581+00:00
-- url     : https://prove2.me/theorems/59f9bf85-5496-552c-89d0-6ebb1a0dbc8b
-- title:
--   Scaffold: D succ eq mul
-- statement:
--   Blueprint D01: the recursion `D Q (i + 1) = D Q i * Q i` (with `i` viewed in `Fin (k + 1)`
--   via `Fin.castSucc`).
--
--   Source: https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/Construction/Digits.lean#L122-L131
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/Construction/Digits.lean#L122-L131

import Definitions.hex_f1.hex_e1.Def_Nikodym_Construction_Scaffold
import Definitions.hex_a0.hex_e8.Def_Nikodym_Construction_Digits
set_option autoImplicit true
open Nikodym
open Nikodym.Scaffold
variable {k : ℕ}

theorem Nikodym.Scaffold.D_succ_eq_mul (Q : Fin (k + 1) → ℕ) (i : Fin k) :
    D Q i.succ = D Q i.castSucc * Q i.castSucc := by sorry
