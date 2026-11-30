-- Prove2me | Theorems.hex_57.hex_2f.Thm_Erdos274_SevenJoin_w_vec_head_add_vec_loc
-- name    : Erdos274.SevenJoin.w_vec_head_add_vec_loc
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T13:59:50.955642+00:00
-- url     : https://prove2.me/theorems/572fccbe-9d61-55ef-81c4-a18afbc85676
-- title:
--   Seven Join: w vec head add vec loc
-- statement:
--   The weight of `v(hⱼ) + v(ℓⱼ)` is `1/[G : Hⱼ]`.
--
--   Source: https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/KnownCases/Solvable/CoveringWeights.lean#L141-L144
-- source:
--   https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/KnownCases/Solvable/CoveringWeights.lean#L141-L144

module
public import Definitions.hex_61.hex_1f.Def_Erdos274_KnownCases_Solvable_DivisorWeight
public import Definitions.hex_b6.hex_17.Def_Erdos274_KnownCases_Solvable_QuotientShadow_Basic
public import Mathlib.Algebra.BigOperators.Field
public import Definitions.hex_f5.hex_8a.Def_Erdos274_KnownCases_Solvable_CoveringWeights
set_option autoImplicit true
@[expose] public section
public section
open Erdos274
open Erdos274.SevenJoin
open Set QuotientShadow ExpWeight ApexCharging DivisorWeight
open scoped ENNReal NNReal Pointwise
universe u v
variable {G : Type u} [Group G] [Fintype G] {κ : Type v} [Fintype κ]
  (C : Group.ExactCovering G κ) (F : Subgroup G) [F.Normal]
  {ι : Type*} {q : ι → ℕ}
variable (hq : ∀ i, (q i).Prime) (hqi : Function.Injective q)
include hq hqi

theorem Erdos274.SevenJoin.w_vec_head_add_vec_loc [Fintype ι] (hsm : Smooth q (Nat.card G)) (j : κ) :
    w (ratio q) (vec q (head C F j) + vec q (loc C F j)) =
      ((((C.parts j).index : ℝ≥0)⁻¹ : ℝ≥0) : ℝ≥0∞) := by sorry
