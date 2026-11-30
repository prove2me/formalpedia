-- Prove2me | Theorems.hex_80.hex_e1.Thm_Erdos274_le_mertensProd_mul_totient
-- name    : Erdos274.le_mertensProd_mul_totient
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:00:55.219047+00:00
-- url     : https://prove2.me/theorems/80e12ce6-fe45-5fc0-afbb-481147de3ce0
-- title:
--   Erdos274: le mertens Prod mul totient
-- statement:
--   `s ≤ M(Q) · φ(s)` when every prime factor of `s` lies in `Q`.
--
--   Source: https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/Arithmetic/Efficiency.lean#L77-L110
-- source:
--   https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/Arithmetic/Efficiency.lean#L77-L110

module
public import Definitions.hex_58.hex_53.Def_Erdos274_Arithmetic_DivisorMass
public import Mathlib.Data.Nat.Totient
public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Definitions.hex_0b.hex_e7.Def_Erdos274_Arithmetic_Efficiency
set_option autoImplicit true
@[expose] public section
public section
open Erdos274
open Finset

theorem Erdos274.le_mertensProd_mul_totient {Q : Finset ℕ} (hQ : ∀ q ∈ Q, q.Prime) {s : ℕ}
    (hsQ : s.primeFactors ⊆ Q) : (s : ℚ) ≤ mertensProd Q * s.totient := by sorry
