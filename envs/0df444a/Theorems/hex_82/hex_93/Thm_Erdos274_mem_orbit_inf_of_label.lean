-- Prove2me | Theorems.hex_82.hex_93.Thm_Erdos274_mem_orbit_inf_of_label
-- name    : Erdos274.mem_orbit_inf_of_label
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:09:41.654793+00:00
-- url     : https://prove2.me/theorems/8293cfe8-1918-42a3-a3da-025bb7e8a8be
-- title:
--   Erdos274: mem orbit inf of label
-- statement:
--   **Same label, same piece.**  Two points of one `K`-orbit with the same label
--   lie in one `(K ⊓ L)`-orbit, provided `|O_K|` is coprime to `|H_x|`.
--
--   Source: https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/KnownCases/Solvable/OrbitUnionBound.lean#L266-L295
-- source:
--   https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/KnownCases/Solvable/OrbitUnionBound.lean#L266-L295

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

theorem Erdos274.mem_orbit_inf_of_label [Finite Ω] (hLH : L ≤ H) (hq : (L.relIndex H).Prime)
    {K : Subgroup G} (hKH : K ≤ H) {x y : Ω} (hy : y ∈ orbit K x)
    (hcop : Nat.Coprime (orbit K x).ncard (Nat.card (H ⊓ stabilizer G x : Subgroup G)))
    (hlab : orbitLabel H L y = orbitLabel H L x) : y ∈ orbit (K ⊓ L : Subgroup G) x := by sorry
