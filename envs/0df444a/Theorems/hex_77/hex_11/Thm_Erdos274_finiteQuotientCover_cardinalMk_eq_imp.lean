-- Prove2me | Theorems.hex_77.hex_11.Thm_Erdos274_finiteQuotientCover_cardinalMk_eq_imp
-- name    : Erdos274.finiteQuotientCover_cardinalMk_eq_imp
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:06:17.09118+00:00
-- url     : https://prove2.me/theorems/77117037-6631-50bd-9f58-fd5a8ad870da
-- title:
--   Erdos274: finite Quotient Cover cardinal Mk eq imp
-- statement:
--   Repeated quotient-part cardinality implies repeated original-part cardinality in all groups.
--
--   Source: https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/ExactCovering/Cardinality.lean#L105-L114
-- source:
--   https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/ExactCovering/Cardinality.lean#L105-L114

module
public import Definitions.hex_e7.hex_5e.Def_Erdos274_ExactCovering_Quotient
public import Definitions.hex_1a.hex_08.Def_Erdos274_ExactCovering_Cardinality
set_option autoImplicit true
@[expose] public section
public section
universe u v
open scoped BigOperators Cardinal Pointwise
open Erdos274
variable {G Q : Type u} [Group G] [Group Q]
variable {ι : Type v} [Fintype ι]

theorem Erdos274.finiteQuotientCover_cardinalMk_eq_imp
    (P : Group.ExactCovering G ι) (i j : ι)
    (h : #(P.finiteQuotientCover.parts i) = #(P.finiteQuotientCover.parts j)) :
    #(P.parts i) = #(P.parts j) := by sorry
