-- Prove2me | Theorems.hex_d3.hex_45.Thm_Erdos274_ncard_smul_coset
-- name    : Erdos274.ncard_smul_coset
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:05:01.714444+00:00
-- url     : https://prove2.me/theorems/d345e964-8a09-4661-8b9f-425774dd6150
-- title:
--   Erdos274: ncard smul coset
-- statement:
--   A left coset has the cardinality of the subgroup.
--
--   Source: https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/FiniteGroup/PrimaryPart.lean#L88-L90
-- source:
--   https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/FiniteGroup/PrimaryPart.lean#L88-L90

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
omit [Finite G]

theorem Erdos274.ncard_smul_coset (x : G) (H : Subgroup G) :
    (x • (H : Set G)).ncard = Nat.card H := by sorry
