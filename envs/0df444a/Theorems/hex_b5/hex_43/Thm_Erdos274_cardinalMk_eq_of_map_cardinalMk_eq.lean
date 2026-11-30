-- Prove2me | Theorems.hex_b5.hex_43.Thm_Erdos274_cardinalMk_eq_of_map_cardinalMk_eq
-- name    : Erdos274.cardinalMk_eq_of_map_cardinalMk_eq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:20:40.125719+00:00
-- url     : https://prove2.me/theorems/b543ee83-0c7a-537b-befd-24f0d7918f39
-- title:
--   Erdos274: cardinal Mk eq of map cardinal Mk eq
-- statement:
--   Equality of mapped subgroup cardinals always lifts when both subgroups contain the kernel.
--
--   Source: https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/ExactCovering/Cardinality.lean#L84-L90
-- source:
--   https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/ExactCovering/Cardinality.lean#L84-L90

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

theorem Erdos274.cardinalMk_eq_of_map_cardinalMk_eq (f : G →* Q) (H K : Subgroup G)
    (hH : f.ker ≤ H) (hK : f.ker ≤ K)
    (hmap : #(H.map f) = #(K.map f)) : #H = #K := by sorry
