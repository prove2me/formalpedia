-- Prove2me | Theorems.hex_73.hex_a7.Thm_Erdos274_mertensProd_le_of_subset
-- name    : Erdos274.mertensProd_le_of_subset
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T13:10:51.4522+00:00
-- url     : https://prove2.me/theorems/73a7d04f-4285-450f-af95-b3bb6a31d38e
-- title:
--   Erdos274: mertens Prod le of subset
-- statement:
--   `M(·)` is monotone in the prime set: every factor `q/(q−1)` is at least `1`,
--   so enlarging the set of primes enlarges the product.
--
--   This is what licenses replacing `M_G′ = M(primes of |G| other than p)` by
--   `Π_p = M(primes below p)` when `p` is the largest prime divisor of `|G|`.
--
--   Source: https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/Arithmetic/Efficiency.lean#L117-L119
-- source:
--   https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/Arithmetic/Efficiency.lean#L117-L119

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

theorem Erdos274.mertensProd_le_of_subset {Q Q' : Finset ℕ} (hQ' : ∀ q ∈ Q', q.Prime)
    (hsub : Q ⊆ Q') : mertensProd Q ≤ mertensProd Q' := by sorry
