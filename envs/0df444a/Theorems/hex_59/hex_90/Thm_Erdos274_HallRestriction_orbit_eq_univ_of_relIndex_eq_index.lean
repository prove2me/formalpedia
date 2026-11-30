-- Prove2me | Theorems.hex_59.hex_90.Thm_Erdos274_HallRestriction_orbit_eq_univ_of_relIndex_eq_index
-- name    : Erdos274.HallRestriction.orbit_eq_univ_of_relIndex_eq_index
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:11:29.66332+00:00
-- url     : https://prove2.me/theorems/59903478-deb3-5777-aebe-a231bfa1c530
-- title:
--   Hall Restriction: orbit eq univ of rel Index eq index
-- statement:
--   If `[K : K ⊓ X] = [G : X]`, the `K`-orbit of the trivial coset is all of
--   `G ⧸ X`: this is `K X = G`.
--
--   Source: https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/KnownCases/Solvable/HallRestriction.lean#L143-L153
-- source:
--   https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/KnownCases/Solvable/HallRestriction.lean#L143-L153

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
variable [Finite G]

theorem Erdos274.HallRestriction.orbit_eq_univ_of_relIndex_eq_index {K X : Subgroup G}
    (h : X.relIndex K = X.index) :
    orbit K ((1 : G) : G ⧸ X) = Set.univ := by sorry
