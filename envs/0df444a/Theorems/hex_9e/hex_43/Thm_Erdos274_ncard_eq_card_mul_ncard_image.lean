-- Prove2me | Theorems.hex_9e.hex_43.Thm_Erdos274_ncard_eq_card_mul_ncard_image
-- name    : Erdos274.ncard_eq_card_mul_ncard_image
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:24:32.9338+00:00
-- url     : https://prove2.me/theorems/9e43be54-6b3a-45c4-a97b-4f33b1ca045d
-- title:
--   Erdos274: ncard eq card mul ncard image
-- statement:
--   A set saturated for the quotient by `P` (closed under the `P`-fibers of
--   its elements) has cardinality `|P|` times the cardinality of its image:
--   it is the preimage of its image (`QuotientGroup.card_preimage_mk`).
--
--   Source: https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/FiniteGroup/PrimaryPart.lean#L173-L179
-- source:
--   https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/FiniteGroup/PrimaryPart.lean#L173-L179

module
public import Mathlib.Algebra.Group.Pointwise.Set.Card
public import Definitions.hex_ed.hex_c8.Def_Erdos274_Counting_FiniteFibers
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.GroupTheory.Perm.Cycle.Type
public import Mathlib.GroupTheory.QuotientGroup.Basic
public import Mathlib.GroupTheory.Sylow
public import Mathlib.Order.BourbakiWitt
public import Definitions.hex_05.hex_33.Def_Erdos274_FiniteGroup_PrimaryPart
set_option autoImplicit true
@[expose] public section
public section
open Erdos274
open scoped Pointwise
variable {G : Type*} [Group G] [Finite G]
omit [Finite G]

theorem Erdos274.ncard_eq_card_mul_ncard_image {P : Subgroup G} {S : Set G}
    (hsat : ∀ x ∈ S, ∀ y : G,
      (QuotientGroup.mk y : G ⧸ P) = QuotientGroup.mk x → y ∈ S) :
    S.ncard = Nat.card P * (QuotientGroup.mk '' S : Set (G ⧸ P)).ncard := by sorry
