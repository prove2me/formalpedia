-- Prove2me | Theorems.hex_b1.hex_12.Thm_Erdos274_Chamber_relIndex_eq_of_coprime
-- name    : Erdos274.Chamber.relIndex_eq_of_coprime
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:11:44.173816+00:00
-- url     : https://prove2.me/theorems/b112f0d5-4cd3-515c-a182-a4c521d54367
-- title:
--   Chamber: rel Index eq of coprime
-- statement:
--   Coprime indices force `[Y₁ : Y₁ ⊓ Y₂] = [F : Y₂]`.
--
--   Source: https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/KnownCases/Solvable/Chamber.lean#L56-L71
-- source:
--   https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/KnownCases/Solvable/Chamber.lean#L56-L71

module
public import Definitions.hex_36.hex_4d.Def_Erdos274_KnownCases_Solvable_SevenJoin
public import Definitions.hex_26.hex_4f.Def_Erdos274_KnownCases_Solvable_HallRestriction
public import Definitions.hex_0e.hex_29.Def_Erdos274_KnownCases_Solvable_Chamber
set_option autoImplicit true
@[expose] public section
public section
open Erdos274
open Erdos274.Chamber
open QuotientShadow SevenJoin
open scoped Pointwise
universe u v
variable {G : Type u} [Group G] [Finite G]

theorem Erdos274.Chamber.relIndex_eq_of_coprime {Y₁ Y₂ F : Subgroup G} (h₁ : Y₁ ≤ F) (h₂ : Y₂ ≤ F)
    (hcop : Nat.Coprime (Y₁.relIndex F) (Y₂.relIndex F)) :
    Y₂.relIndex Y₁ = Y₂.relIndex F := by sorry
