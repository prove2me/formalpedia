-- Prove2me | Theorems.hex_ae.hex_76.Thm_Erdos274_stab_le_iff_base
-- name    : Erdos274.stab_le_iff_base
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T13:58:55.872163+00:00
-- url     : https://prove2.me/theorems/ae766b70-7b99-524d-a49d-d9140ad46de5
-- title:
--   Erdos274: stab le iff base
-- statement:
--   "`H_x ≤ L`" is the same at a point and at its base point.
--
--   Source: https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/KnownCases/Solvable/OrbitUnionBound.lean#L150-L167
-- source:
--   https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/KnownCases/Solvable/OrbitUnionBound.lean#L150-L167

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
variable (H : Subgroup G)
variable (L : Subgroup G) [hN : (L.subgroupOf H).Normal]
variable {H L}

theorem Erdos274.stab_le_iff_base (hLH : L ≤ H) (ω : Ω) :
    H ⊓ stabilizer G ω ≤ L ↔ H ⊓ stabilizer G (orbitBase H ω) ≤ L := by sorry
