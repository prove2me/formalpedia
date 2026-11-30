-- Prove2me | Theorems.hex_64.hex_0d.Thm_Erdos274_Group_ExactCovering_exists_equal_index_of_finiteQuotientCover
-- name    : Erdos274.Group.ExactCovering.exists_equal_index_of_finiteQuotientCover
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:05:59.71382+00:00
-- url     : https://prove2.me/theorems/640d619c-5337-4ad7-bca0-096723fe5001
-- title:
--   Exact Covering: exists equal index of finite Quotient Cover
-- statement:
--   If the canonical finite quotient cover has repeated indices, so does the original cover.
--
--   Source: https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/ExactCovering/Quotient.lean#L250-L256
-- source:
--   https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/ExactCovering/Quotient.lean#L250-L256

module
public import Definitions.hex_a4.hex_5b.Def_Erdos274_ExactCovering_FiniteIndex
public import Definitions.hex_e7.hex_5e.Def_Erdos274_ExactCovering_Quotient
set_option autoImplicit true
@[expose] public section
public section
universe u v
open scoped Cardinal Pointwise
open Erdos274
variable {G : Type u} [Group G] {ι : Type v} [Fintype ι]
open Erdos274.Group Erdos274.Group.ExactCovering
variable (P : Group.ExactCovering G ι)
variable (P : Group.ExactCovering G ι)

theorem Erdos274.Group.ExactCovering.exists_equal_index_of_finiteQuotientCover
    (h : ∃ i j, i ≠ j ∧ (P.finiteQuotientCover.parts i).index =
      (P.finiteQuotientCover.parts j).index) :
    ∃ i j, i ≠ j ∧ (P.parts i).index = (P.parts j).index := by sorry
