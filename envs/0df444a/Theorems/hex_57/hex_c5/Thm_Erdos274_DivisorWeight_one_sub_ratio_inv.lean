-- Prove2me | Theorems.hex_57.hex_c5.Thm_Erdos274_DivisorWeight_one_sub_ratio_inv
-- name    : Erdos274.DivisorWeight.one_sub_ratio_inv
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T13:58:32.654782+00:00
-- url     : https://prove2.me/theorems/57c5df50-81bb-5504-a30b-b6b1a9227c03
-- title:
--   Divisor Weight: one sub ratio inv
-- statement:
--   The Divisor Weight construction uses the one sub ratio inv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/KnownCases/Solvable/DivisorWeight.lean#L93-L96
-- source:
--   https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/KnownCases/Solvable/DivisorWeight.lean#L93-L96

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

theorem Erdos274.DivisorWeight.one_sub_ratio_inv (hq : ∀ i, (q i).Prime) (i : ι) :
    (1 - ratio q i)⁻¹ = (((1 - ratioN q i)⁻¹ : ℝ≥0) : ℝ≥0∞) := by sorry
