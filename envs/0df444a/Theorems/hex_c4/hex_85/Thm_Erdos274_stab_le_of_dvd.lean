-- Prove2me | Theorems.hex_c4.hex_85.Thm_Erdos274_stab_le_of_dvd
-- name    : Erdos274.stab_le_of_dvd
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T13:59:04.060682+00:00
-- url     : https://prove2.me/theorems/c4851161-21c0-5835-93f6-1db709838703
-- title:
--   Erdos274: stab le of dvd
-- statement:
--   Coprimality turns `q ∣ |O|` into `H_x ≤ L`.
--
--   Source: https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/KnownCases/Solvable/OrbitUnionBound.lean#L255-L262
-- source:
--   https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/KnownCases/Solvable/OrbitUnionBound.lean#L255-L262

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

theorem Erdos274.stab_le_of_dvd (hq : (L.relIndex H).Prime) (x : Ω) {n : ℕ}
    (hcop : Nat.Coprime n (Nat.card (H ⊓ stabilizer G x : Subgroup G)))
    (hdvd : L.relIndex H ∣ n) : H ⊓ stabilizer G x ≤ L := by sorry
