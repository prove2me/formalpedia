-- Prove2me | Theorems.hex_55.hex_c4.Thm_DensityHalesJewett_IsInsensitive_exists_disjoint_subspaces_iInter
-- name    : DensityHalesJewett.IsInsensitive.exists_disjoint_subspaces_iInter
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T20:47:31.159277+00:00
-- url     : https://prove2.me/theorems/55c4401f-7ff8-549c-93df-9496826446f5
-- title:
--   Is Insensitive: exists disjoint subspaces i Inter
-- statement:
--   An intersection of insensitive families can be tiled by disjoint subspaces.
--
--   Source: https://github.com/gdahia/DensityHalesJewett/blob/1285e649d0256a848d4693377dd1244065ac49ff/DensityHalesJewett/Insensitive.lean#L1331-L1343
-- source:
--   https://github.com/gdahia/DensityHalesJewett/blob/1285e649d0256a848d4693377dd1244065ac49ff/DensityHalesJewett/Insensitive.lean#L1331-L1343

module
public import Definitions.hex_b5.hex_da.Def_DensityHalesJewett_UniformFibers
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Order.Preorder.Finite
public import Definitions.hex_6b.hex_1d.Def_DensityHalesJewett_Insensitive
set_option autoImplicit true
@[expose] public section
public section
open Finset
open Combinatorics
open scoped BigOperators
open DensityHalesJewett
open DensityHalesJewett.IsInsensitive

theorem DensityHalesJewett.IsInsensitive.exists_disjoint_subspaces_iInter {k : ℕ} (r m n : ℕ) (hDHJ : HasDensityHJ k)
    (hr₀ : 1 ≤ r) (hrk : r ≤ k) (hm : 1 ≤ m)
    (β : ℝ) (hβ₀ : 0 < β)
    (hn : intersectionTilingBound k r m β ≤ n)
    (D : Fin r → Finset (Fin n → Fin (k + 1)))
    (hD : ∀ i, IsInsensitive (Fin.castLE hrk i).castSucc (Fin.last k) (D i))
    (hDβ : 2 * r * β ≤ ((intersection D).dens : ℝ)) :
    ∃ 𝒱 : Set (Combinatorics.Subspace (Fin m) (Fin (k + 1)) (Fin n)),
      𝒱.Finite ∧
      (∀ V ∈ 𝒱, Subspace.IsContained V (intersection D)) ∧
      (𝒱.PairwiseDisjoint fun V ↦ (Subspace.range V : Set (Fin n → Fin (k + 1)))) ∧
      ((uncovered (intersection D) 𝒱).dens : ℝ) < 2 * r * β := by sorry
