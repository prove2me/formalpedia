-- Prove2me | Theorems.hex_5e.hex_93.Thm_Erdos274_HallRestriction_fiberPart_index
-- name    : Erdos274.HallRestriction.fiberPart_index
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:11:36.868586+00:00
-- url     : https://prove2.me/theorems/5e931d0b-63ca-401d-96c9-3d08bc75a126
-- title:
--   Hall Restriction: fiber Part index
-- statement:
--   The parts of the restricted covering have the relative index
--   `mᵢ = [K : K ⊓ Xᵢ]`.
--
--   Source: https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/KnownCases/Solvable/HallRestriction.lean#L190-L192
-- source:
--   https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/KnownCases/Solvable/HallRestriction.lean#L190-L192

module
public import Definitions.hex_bf.hex_de.Def_Erdos274_ExactCovering_Counting_Volume
public import Definitions.hex_dc.hex_b0.Def_Erdos274_KnownCases_Solvable_OrbitUnionBound
public import Definitions.hex_26.hex_4f.Def_Erdos274_KnownCases_Solvable_HallRestriction
set_option autoImplicit true
@[expose] public section
public section
universe u v
open Erdos274
open Erdos274.HallRestriction
open MulAction Finset
open scoped Pointwise
variable {G : Type u} [Group G]
variable {ι : Type v} [Fintype ι]

theorem Erdos274.HallRestriction.fiberPart_index (P : Group.ExactCovering G ι) (K : Subgroup G) {x : G}
    (i : P.FiberIndex K x) :
    (P.fiberPart (x := x) K i).index = (P.parts i.1).relIndex K := by sorry
