-- Prove2me | Theorems.hex_a2.hex_24.Thm_Erdos274_stab_inf_le_iff_smul
-- name    : Erdos274.stab_inf_le_iff_smul
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:09:39.818746+00:00
-- url     : https://prove2.me/theorems/a2244eaf-33e2-40d9-abed-a4534975dc81
-- title:
--   Erdos274: stab inf le iff smul
-- statement:
--   "`K_x ≤ L`" is constant along a `K`-orbit.
--
--   Source: https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/KnownCases/Solvable/OrbitUnionBound.lean#L213-L228
-- source:
--   https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/KnownCases/Solvable/OrbitUnionBound.lean#L213-L228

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

theorem Erdos274.stab_inf_le_iff_smul (hLH : L ≤ H) {K : Subgroup G} (hKH : K ≤ H) (k : K) (ω : Ω) :
    stabilizer G ((k : G) • ω) ⊓ K ≤ L ↔ stabilizer G ω ⊓ K ≤ L := by sorry
