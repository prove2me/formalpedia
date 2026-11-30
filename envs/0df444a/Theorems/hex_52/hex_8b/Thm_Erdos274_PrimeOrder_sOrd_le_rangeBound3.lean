-- Prove2me | Theorems.hex_52.hex_8b.Thm_Erdos274_PrimeOrder_sOrd_le_rangeBound3
-- name    : Erdos274.PrimeOrder.sOrd_le_rangeBound3
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T13:56:50.364203+00:00
-- url     : https://prove2.me/theorems/528bc1ab-b6de-42b3-a760-3982f6527774
-- title:
--   Prime Order: s Ord le range Bound3
-- statement:
--   `S_p ≤ rangeBound3 a b` for every prime `p` in `[a, b]` with `5 ≤ p`.
--
--   Source: https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/Arithmetic/PrimeOrder.lean#L318-L342
-- source:
--   https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/Arithmetic/PrimeOrder.lean#L318-L342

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

theorem Erdos274.PrimeOrder.sOrd_le_rangeBound3 {a b p : ℕ} (hp : p.Prime) (h5 : 5 ≤ p) (hap : a ≤ p)
    (hpb : p ≤ b) : sOrd p ≤ rangeBound3 a b := by sorry
