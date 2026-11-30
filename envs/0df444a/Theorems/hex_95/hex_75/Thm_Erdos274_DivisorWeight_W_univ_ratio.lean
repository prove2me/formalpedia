-- Prove2me | Theorems.hex_95.hex_75.Thm_Erdos274_DivisorWeight_W_univ_ratio
-- name    : Erdos274.DivisorWeight.W_univ_ratio
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T13:41:33.328075+00:00
-- url     : https://prove2.me/theorems/95755d9c-5e22-4e0e-b136-f767bf91967d
-- title:
--   Divisor Weight: W univ ratio
-- statement:
--   **`W(ℕ^ι) = Π`.**
--
--   Source: https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/KnownCases/Solvable/DivisorWeight.lean#L190-L192
-- source:
--   https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/KnownCases/Solvable/DivisorWeight.lean#L190-L192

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

theorem Erdos274.DivisorWeight.W_univ_ratio : W (ratio q) univ = (PiN q : ℝ≥0∞) := by sorry
