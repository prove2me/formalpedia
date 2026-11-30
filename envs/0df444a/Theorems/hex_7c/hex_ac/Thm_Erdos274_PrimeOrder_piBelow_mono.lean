-- Prove2me | Theorems.hex_7c.hex_ac.Thm_Erdos274_PrimeOrder_piBelow_mono
-- name    : Erdos274.PrimeOrder.piBelow_mono
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:01:05.36624+00:00
-- url     : https://prove2.me/theorems/7cac01e4-765f-589a-8702-cd6927a2450d
-- title:
--   Prime Order: pi Below mono
-- statement:
--   `Π_p` is monotone in `p`: more primes, more factors, each at least `1`.
--
--   Source: https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/Arithmetic/PrimeOrder.lean#L249-L251
-- source:
--   https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/Arithmetic/PrimeOrder.lean#L249-L251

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

theorem Erdos274.PrimeOrder.piBelow_mono {m n : ℕ} (h : m ≤ n) : piBelow m ≤ piBelow n := by sorry
