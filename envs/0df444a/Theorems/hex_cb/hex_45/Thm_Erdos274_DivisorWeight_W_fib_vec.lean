-- Prove2me | Theorems.hex_cb.hex_45.Thm_Erdos274_DivisorWeight_W_fib_vec
-- name    : Erdos274.DivisorWeight.W_fib_vec
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:08:48.569796+00:00
-- url     : https://prove2.me/theorems/cb454006-dd1f-4770-9174-e8e25184e254
-- title:
--   Divisor Weight: W fib vec
-- statement:
--   **The mass of the fibre over `v(e)` is `Π·φ(n/e)/n`.**
--
--   Source: https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/KnownCases/Solvable/DivisorWeight.lean#L296-L341
-- source:
--   https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/KnownCases/Solvable/DivisorWeight.lean#L296-L341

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
variable (hq : ∀ i, (q i).Prime)
include hq
variable (hqi : Function.Injective q)
include hqi

theorem Erdos274.DivisorWeight.W_fib_vec {n e : ℕ} (hn : Smooth q n) (he : e ∣ n) :
    W (ratio q) (fib (vec q n) (vec q e)) =
      (((PiN q * (n / e).totient / n : ℝ≥0)) : ℝ≥0∞) := by sorry
