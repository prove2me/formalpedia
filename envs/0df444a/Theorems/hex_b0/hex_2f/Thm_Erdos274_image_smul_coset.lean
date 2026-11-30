-- Prove2me | Theorems.hex_b0.hex_2f.Thm_Erdos274_image_smul_coset
-- name    : Erdos274.image_smul_coset
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:05:04.594935+00:00
-- url     : https://prove2.me/theorems/b02fcb5e-fbf0-42fe-b6ef-26de3cc2bc9b
-- title:
--   Erdos274: image smul coset
-- statement:
--   A monoid hom maps a coset onto a coset of the image subgroup.
--
--   Source: https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/FiniteGroup/PrimaryPart.lean#L143-L145
-- source:
--   https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/FiniteGroup/PrimaryPart.lean#L143-L145

module
public import Mathlib.Algebra.Group.Pointwise.Set.Card
public import Definitions.hex_ed.hex_c8.Def_Erdos274_Counting_FiniteFibers
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.GroupTheory.Perm.Cycle.Type
public import Mathlib.GroupTheory.QuotientGroup.Basic
public import Mathlib.GroupTheory.Sylow
public import Mathlib.Order.BourbakiWitt
public import Definitions.hex_05.hex_33.Def_Erdos274_FiniteGroup_PrimaryPart
set_option autoImplicit true
@[expose] public section
public section
open Erdos274
open scoped Pointwise
variable {G : Type*} [Group G] [Finite G]
variable {G' : Type*} [Group G']
omit [Finite G]

theorem Erdos274.image_smul_coset (f : G →* G') (x : G) (L : Subgroup G) :
    f '' (x • (L : Set G)) = f x • ((L.map f : Subgroup G') : Set G') := by sorry
