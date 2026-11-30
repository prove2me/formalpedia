-- Prove2me | Theorems.hex_cd.hex_57.Thm_Erdos274_HallRestriction_mem_fiberIndex_of_relIndex_eq_index
-- name    : Erdos274.HallRestriction.mem_fiberIndex_of_relIndex_eq_index
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:11:42.986137+00:00
-- url     : https://prove2.me/theorems/cd57bcab-3346-451a-b94e-191c55bbb308
-- title:
--   Hall Restriction: mem fiber Index of rel Index eq index
-- statement:
--   **Lemma H (2)**, the `J`-anchor: a part whose relative index equals its
--   index is active in *every* coset of `K`.
--
--   Source: https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/KnownCases/Solvable/HallRestriction.lean#L196-L199
-- source:
--   https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/KnownCases/Solvable/HallRestriction.lean#L196-L199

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

theorem Erdos274.HallRestriction.mem_fiberIndex_of_relIndex_eq_index [Finite G] (P : Group.ExactCovering G ι)
    {K : Subgroup G} {j : ι} (h : (P.parts j).relIndex K = (P.parts j).index) (x : G) :
    ((P.reps j • (P.parts j : Set G)) ∩ (x • (K : Set G))).Nonempty := by sorry
