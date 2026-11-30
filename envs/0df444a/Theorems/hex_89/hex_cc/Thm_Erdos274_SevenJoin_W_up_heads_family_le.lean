-- Prove2me | Theorems.hex_89.hex_cc.Thm_Erdos274_SevenJoin_W_up_heads_family_le
-- name    : Erdos274.SevenJoin.W_up_heads_family_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T13:59:53.995619+00:00
-- url     : https://prove2.me/theorems/89cc88fa-4fdd-42a3-831c-f69609eb3eae
-- title:
--   Seven Join: W up heads family le
-- statement:
--   **Lemma O on the heads of a family `T`**:
--   `W(up{v(hⱼ) : j ∈ T}) ≤ Π·|⋃_{j∈T} shadowⱼ|/[G:F]`.
--
--   Source: https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/KnownCases/Solvable/CoveringWeights.lean#L157-L174
-- source:
--   https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/KnownCases/Solvable/CoveringWeights.lean#L157-L174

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

theorem Erdos274.SevenJoin.W_up_heads_family_le [Fintype ι] [Group.IsSolvable G] (hsm : Smooth q (Nat.card G))
    (T : Finset κ) :
    W (ratio q) (up (((T.image (head C F)).image (vec q) : Finset (ι → ℕ)) :
      Set (ι → ℕ))) ≤
        (PiN q : ℝ≥0∞) * (((((⋃ j ∈ T, shadow C F j).ncard : ℝ≥0) / F.index : ℝ≥0)) :
          ℝ≥0∞) := by sorry
