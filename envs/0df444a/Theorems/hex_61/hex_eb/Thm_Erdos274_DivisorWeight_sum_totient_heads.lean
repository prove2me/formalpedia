-- Prove2me | Theorems.hex_61.hex_eb.Thm_Erdos274_DivisorWeight_sum_totient_heads
-- name    : Erdos274.DivisorWeight.sum_totient_heads
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:08:53.074873+00:00
-- url     : https://prove2.me/theorems/61eb00e5-300a-429d-bc80-198524b469ff
-- title:
--   Divisor Weight: sum totient heads
-- statement:
--   The divisor-mass side of the identity: summing `φ(n/e)` over the divisors
--   `e ∣ n` above some head is `μ(D({n/h}))`.
--
--   Source: https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/KnownCases/Solvable/DivisorWeight.lean#L349-L370
-- source:
--   https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/KnownCases/Solvable/DivisorWeight.lean#L349-L370

module
public import Definitions.hex_c9.hex_eb.Def_Erdos274_KnownCases_Solvable_ApexCharging
public import Definitions.hex_3d.hex_8c.Def_Erdos274_KnownCases_Solvable_GeometricShadow_UpSet
public import Mathlib.Data.Nat.Totient
public import Definitions.hex_61.hex_1f.Def_Erdos274_KnownCases_Solvable_DivisorWeight
set_option autoImplicit true
@[expose] public section
public section
open Erdos274
open Erdos274.DivisorWeight
open Set ExpWeight ApexCharging GeometricShadow
open scoped ENNReal NNReal
variable {ι : Type*}
variable {q : ι → ℕ}
variable [Fintype ι]

theorem Erdos274.DivisorWeight.sum_totient_heads {n : ℕ} (hn : n ≠ 0) (H : Finset ℕ) (hH : ∀ h ∈ H, h ∣ n) :
    ∑ e ∈ n.divisors, (if ∃ h ∈ H, h ∣ e then (n / e).totient else 0) =
      divisorMass (H.image (n / ·)) := by sorry
