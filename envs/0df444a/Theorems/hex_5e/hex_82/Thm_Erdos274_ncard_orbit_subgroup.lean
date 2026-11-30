-- Prove2me | Theorems.hex_5e.hex_82.Thm_Erdos274_ncard_orbit_subgroup
-- name    : Erdos274.ncard_orbit_subgroup
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T13:58:54.714431+00:00
-- url     : https://prove2.me/theorems/5e82b224-918d-42fd-ae6b-8fa1436a343b
-- title:
--   Erdos274: ncard orbit subgroup
-- statement:
--   Orbit–stabiliser for a subgroup, as a relative index.
--
--   Source: https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/KnownCases/Solvable/OrbitUnionBound.lean#L69-L72
-- source:
--   https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/KnownCases/Solvable/OrbitUnionBound.lean#L69-L72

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

theorem Erdos274.ncard_orbit_subgroup (K : Subgroup G) (x : Ω) :
    (orbit K x).ncard = (stabilizer G x).relIndex K := by sorry
