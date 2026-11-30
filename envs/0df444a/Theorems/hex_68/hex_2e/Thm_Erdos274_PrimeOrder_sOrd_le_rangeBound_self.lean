-- Prove2me | Theorems.hex_68.hex_2e.Thm_Erdos274_PrimeOrder_sOrd_le_rangeBound_self
-- name    : Erdos274.PrimeOrder.sOrd_le_rangeBound_self
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:01:11.151604+00:00
-- url     : https://prove2.me/theorems/682eb053-3a8e-4b8f-b325-fed24de90f39
-- title:
--   Prime Order: s Ord le range Bound self
-- statement:
--   **The order-free bound.**  Every term of `S_p` is at most both `q⁻²` and
--   `(p+1)⁻¹`.
--
--   Source: https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/Arithmetic/PrimeOrder.lean#L227-L243
-- source:
--   https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/Arithmetic/PrimeOrder.lean#L227-L243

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

theorem Erdos274.PrimeOrder.sOrd_le_rangeBound_self {p : ℕ} (hp : p.Prime) : sOrd p ≤ rangeBound p p := by sorry
