-- Prove2me | Theorems.hex_55.hex_e6.Thm_Erdos274_HallRestriction_hall_restriction_mass
-- name    : Erdos274.HallRestriction.hall_restriction_mass
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:29:33.300828+00:00
-- url     : https://prove2.me/theorems/55e6b6cd-e76a-4a2f-8bbe-1799151311d9
-- title:
--   Hall Restriction: hall restriction mass
-- statement:
--   **Lemma H (3)**: the mass identity for the restriction of an exact covering
--   to a coset of `K`.  The parts in `J` — in the application, the `p`-free ones,
--   by `relIndex_eq_index_of_pComplement` — keep their original index and are
--   present in every coset, so the remaining (`p`-divisible) parts carry the
--   complementary mass `1 − Σ_J 1/nⱼ`, independently of the coset.
--
--   Source: https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/KnownCases/Solvable/HallRestriction.lean#L207-L235
-- source:
--   https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/KnownCases/Solvable/HallRestriction.lean#L207-L235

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
open Classical

theorem Erdos274.HallRestriction.hall_restriction_mass [Finite G] (P : Group.ExactCovering G ι)
    (K : Subgroup G) (x : G) (J : Finset ι)
    (hJ : ∀ j ∈ J, (P.parts j).relIndex K = (P.parts j).index) :
    ∑ i ∈ (Finset.univ.filter fun i ↦
        ((P.reps i • (P.parts i : Set G)) ∩ (x • (K : Set G))).Nonempty) \ J,
          ((P.parts i).relIndex K : ℚ)⁻¹
      = 1 - ∑ j ∈ J, ((P.parts j).index : ℚ)⁻¹ := by sorry
