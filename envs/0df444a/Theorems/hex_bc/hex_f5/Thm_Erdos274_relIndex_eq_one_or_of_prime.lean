-- Prove2me | Theorems.hex_bc.hex_f5.Thm_Erdos274_relIndex_eq_one_or_of_prime
-- name    : Erdos274.relIndex_eq_one_or_of_prime
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T13:58:55.951703+00:00
-- url     : https://prove2.me/theorems/bcf5a1ca-8afd-47bd-84d7-f9f711ad309f
-- title:
--   Erdos274: rel Index eq one or of prime
-- statement:
--   At a normal step `L ◁ H` of prime index `q`, a subgroup `A ≤ H` meets `L`
--   with relative index `1` or `q`.
--
--   Source: https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/KnownCases/Solvable/OrbitUnionBound.lean#L76-L82
-- source:
--   https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/KnownCases/Solvable/OrbitUnionBound.lean#L76-L82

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

theorem Erdos274.relIndex_eq_one_or_of_prime {H L A : Subgroup G} (hAH : A ≤ H)
    (hN : (L.subgroupOf H).Normal) (hq : (L.relIndex H).Prime) :
    L.relIndex A = 1 ∨ L.relIndex A = L.relIndex H := by sorry
