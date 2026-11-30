-- Prove2me | Theorems.hex_d0.hex_9b.Thm_Erdos274_Chamber_false_of_covering_chamber
-- name    : Erdos274.Chamber.false_of_covering_chamber
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:12:03.548032+00:00
-- url     : https://prove2.me/theorems/d09bbc57-5b2d-4a93-964f-35079ef4d419
-- title:
--   Chamber: false of covering chamber
-- statement:
--   **`false_of_covering` with `hsep` and the 7-chamber discharged.**  The
--   remaining group-theoretic inputs are (CB) and the exact-8 chamber: a part
--   sharing an `F`-coset with an exact-8 part, whose local index is even (which
--   `two_dvd_of_meet` proves), has `7 ∣ ℓ` or `2^{ord₇ 2} ∣ ℓ`.
--
--   Source: https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/KnownCases/Solvable/Chamber.lean#L188-L200
-- source:
--   https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/KnownCases/Solvable/Chamber.lean#L188-L200

module
public import Definitions.hex_36.hex_4d.Def_Erdos274_KnownCases_Solvable_SevenJoin
public import Definitions.hex_26.hex_4f.Def_Erdos274_KnownCases_Solvable_HallRestriction
public import Definitions.hex_0e.hex_29.Def_Erdos274_KnownCases_Solvable_Chamber
set_option autoImplicit true
@[expose] public section
public section
open Erdos274
open Erdos274.Chamber
open QuotientShadow SevenJoin
open scoped Pointwise
universe u v
variable {G : Type u} [Group G] [Fintype G] {κ : Type v} [Fintype κ]
  (C : Group.ExactCovering G κ) (F : Subgroup G)

theorem Erdos274.Chamber.false_of_covering_chamber [Group.IsSolvable G] [F.Normal]
    (hG : ∀ p, p.Prime → p ∣ Nat.card G → p ≤ 7)
    (hdist : Set.InjOn (fun j ↦ (C.parts j).index) (nonUniv C F))
    (hne : (nonUniv C F).Nonempty)
    (hCB : ∀ j ∈ nonUniv C F, 7 ∣ loc C F j ∨ 2 ^ orderOf (2 : ZMod 7) ∣ loc C F j ∨
      3 ^ orderOf (3 : ZMod 7) ∣ loc C F j ∨ 5 ^ orderOf (5 : ZMod 7) ∣ loc C F j)
    (h8 : ∀ j k, loc C F j = 2 ^ orderOf (2 : ZMod 7) →
      ∀ δ ∈ shadow C F j, δ ∈ shadow C F k → 2 ∣ loc C F k →
        7 ∣ loc C F k ∨ 2 ^ orderOf (2 : ZMod 7) ∣ loc C F k) : False := by sorry
