-- Prove2me | Theorems.hex_7e.hex_10.Thm_Erdos274_ncard_orbit_inf_smul
-- name    : Erdos274.ncard_orbit_inf_smul
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:09:41.736909+00:00
-- url     : https://prove2.me/theorems/7e106258-28a8-47e4-a80f-23a7b999692d
-- title:
--   Erdos274: ncard orbit inf smul
-- statement:
--   The `(K ⊓ L)`-orbits inside one `K`-orbit all have the same size.
--
--   Source: https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/KnownCases/Solvable/OrbitUnionBound.lean#L231-L252
-- source:
--   https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/KnownCases/Solvable/OrbitUnionBound.lean#L231-L252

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
variable {H L : Subgroup G} [hN : (L.subgroupOf H).Normal]

theorem Erdos274.ncard_orbit_inf_smul (hLH : L ≤ H) (hq : (L.relIndex H).Prime) {K : Subgroup G}
    (hKH : K ≤ H) (k : K) (ω : Ω) :
    (orbit (K ⊓ L : Subgroup G) ((k : G) • ω)).ncard =
      (orbit (K ⊓ L : Subgroup G) ω).ncard := by sorry
