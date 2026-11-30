-- Prove2me | Theorems.hex_b4.hex_6e.Thm_Erdos274_exactCovering_exists_equal_cardinalMk_of_infinite
-- name    : Erdos274.exactCovering_exists_equal_cardinalMk_of_infinite
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:21:05.306191+00:00
-- url     : https://prove2.me/theorems/b46eda43-88fe-4715-9e14-28abdc25cfe9
-- title:
--   Erdos274: exact Covering exists equal cardinal Mk of infinite
-- statement:
--   The desired repeated-cardinality conclusion is automatic for infinite ambient groups.
--
--   Source: https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/ExactCovering/Cardinality.lean#L168-L175
-- source:
--   https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/ExactCovering/Cardinality.lean#L168-L175

module
public import Definitions.hex_e7.hex_5e.Def_Erdos274_ExactCovering_Quotient
public import Definitions.hex_1a.hex_08.Def_Erdos274_ExactCovering_Cardinality
set_option autoImplicit true
@[expose] public section
public section
universe u v
open scoped BigOperators Cardinal Pointwise
open Erdos274
variable {G : Type u} [Group G]
variable {ι : Type v} [Fintype ι]

theorem Erdos274.exactCovering_exists_equal_cardinalMk_of_infinite [Infinite G]
    (P : Group.ExactCovering G ι) (hι : 1 < Fintype.card ι) :
    ∃ i j, i ≠ j ∧ #(P.parts i) = #(P.parts j) := by sorry
