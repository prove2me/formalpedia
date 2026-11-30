-- Prove2me | Theorems.hex_d5.hex_41.Thm_Erdos274_DivisorWeight_primeFactors_div
-- name    : Erdos274.DivisorWeight.primeFactors_div
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:08:13.419661+00:00
-- url     : https://prove2.me/theorems/d5418394-7805-4b55-af67-46db646fb779
-- title:
--   Divisor Weight: prime Factors div
-- statement:
--   The primes of `n/e` are the coordinates where `v(e) < v(n)`.
--
--   Source: https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/KnownCases/Solvable/DivisorWeight.lean#L149-L164
-- source:
--   https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/KnownCases/Solvable/DivisorWeight.lean#L149-L164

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

theorem Erdos274.DivisorWeight.primeFactors_div [Fintype ι] {n e : ℕ} (hn : Smooth q n) (he : e ∣ n) :
    (n / e).primeFactors = (Finset.univ.filter fun i ↦ vec q e i < vec q n i).image q := by sorry
