-- Prove2me | Theorems.hex_8a.hex_c8.Thm_Erdos274_PrimeOrder_three_le_ordMod
-- name    : Erdos274.PrimeOrder.three_le_ordMod
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:01:10.408711+00:00
-- url     : https://prove2.me/theorems/8ac8e4f5-93c9-5a9e-9994-40e651ea762d
-- title:
--   Prime Order: three le ord Mod
-- statement:
--   `ord_p q ≥ 3` for a prime `q < p` when `p ≥ 5`.
--
--   Source: https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/Arithmetic/PrimeOrder.lean#L284-L303
-- source:
--   https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/Arithmetic/PrimeOrder.lean#L284-L303

module
public import Definitions.hex_0b.hex_e7.Def_Erdos274_Arithmetic_Efficiency
public import Mathlib.NumberTheory.PrimeCounting
public import Mathlib.FieldTheory.Finite.Basic
public import Definitions.hex_b1.hex_05.Def_Erdos274_Arithmetic_PrimeOrder
set_option autoImplicit true
@[expose] public section
public section
open Erdos274
open Erdos274.PrimeOrder
open Finset

theorem Erdos274.PrimeOrder.three_le_ordMod {p q : ℕ} (hp : p.Prime) (h5 : 5 ≤ p) (hq : q.Prime) (hqp : q < p) :
    3 ≤ ordMod p q := by sorry
