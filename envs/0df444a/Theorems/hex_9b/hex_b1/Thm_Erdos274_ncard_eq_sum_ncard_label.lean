-- Prove2me | Theorems.hex_9b.hex_b1.Thm_Erdos274_ncard_eq_sum_ncard_label
-- name    : Erdos274.ncard_eq_sum_ncard_label
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:09:45.202017+00:00
-- url     : https://prove2.me/theorems/9bb1bd3d-71de-56a9-9578-bda978a4059d
-- title:
--   Erdos274: ncard eq sum ncard label
-- statement:
--   Counting a finite set through the fibres of a labelling.
--
--   Source: https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/KnownCases/Solvable/OrbitUnionBound.lean#L300-L302
-- source:
--   https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/KnownCases/Solvable/OrbitUnionBound.lean#L300-L302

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

theorem Erdos274.ncard_eq_sum_ncard_label {γ : Type*} [Fintype γ] [Finite Ω]
    (S : Set Ω) (f : Ω → γ) : S.ncard = ∑ c : γ, (S ∩ {x | f x = c}).ncard := by sorry
