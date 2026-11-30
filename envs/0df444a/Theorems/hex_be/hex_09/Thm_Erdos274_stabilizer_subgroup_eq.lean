-- Prove2me | Theorems.hex_be.hex_09.Thm_Erdos274_stabilizer_subgroup_eq
-- name    : Erdos274.stabilizer_subgroup_eq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:09:18.642889+00:00
-- url     : https://prove2.me/theorems/be094f4d-1eae-56a7-9a03-6453c95a7a92
-- title:
--   Erdos274: stabilizer subgroup eq
-- statement:
--   The stabiliser in a subgroup `K` is the stabiliser in `G` restricted to `K`.
--
--   Source: https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/KnownCases/Solvable/OrbitUnionBound.lean#L63-L66
-- source:
--   https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/KnownCases/Solvable/OrbitUnionBound.lean#L63-L66

module
public import Definitions.hex_ed.hex_c8.Def_Erdos274_Counting_FiniteFibers
public import Definitions.hex_58.hex_53.Def_Erdos274_Arithmetic_DivisorMass
public import Definitions.hex_b0.hex_1b.Def_Erdos274_FiniteGroup_PrimeNormalChain
public import Definitions.hex_05.hex_33.Def_Erdos274_FiniteGroup_PrimaryPart
public import Definitions.hex_7a.hex_2f.Def_Erdos274_FiniteGroup_SolvablePrimeNormalChain
public import Mathlib.GroupTheory.SpecificGroups.Cyclic
public import Definitions.hex_dc.hex_b0.Def_Erdos274_KnownCases_Solvable_OrbitUnionBound
set_option autoImplicit true
@[expose] public section
public section
open Erdos274
open MulAction Finset
universe u v w
variable {G : Type u} [Group G] {Ω : Type v} [MulAction G Ω]

theorem Erdos274.stabilizer_subgroup_eq (K : Subgroup G) (x : Ω) :
    stabilizer K x = (stabilizer G x).subgroupOf K := by sorry
