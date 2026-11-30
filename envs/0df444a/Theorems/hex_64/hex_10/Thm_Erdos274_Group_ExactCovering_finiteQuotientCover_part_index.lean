-- Prove2me | Theorems.hex_64.hex_10.Thm_Erdos274_Group_ExactCovering_finiteQuotientCover_part_index
-- name    : Erdos274.Group.ExactCovering.finiteQuotientCover_part_index
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:05:58.723418+00:00
-- url     : https://prove2.me/theorems/6410c83a-f170-472a-b731-34490e159b9d
-- title:
--   Exact Covering: finite Quotient Cover part index
-- statement:
--   Descent to the common-core quotient preserves every subgroup index exactly.
--
--   Source: https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/ExactCovering/Quotient.lean#L245-L247
-- source:
--   https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/ExactCovering/Quotient.lean#L245-L247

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

theorem Erdos274.Group.ExactCovering.finiteQuotientCover_part_index (i : ι) :
    (P.finiteQuotientCover.parts i).index = (P.parts i).index := by sorry
