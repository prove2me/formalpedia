-- Prove2me | Theorems.hex_66.hex_8d.Thm_Erdos274_HallRestriction_relIndex_eq_index_of_pComplement
-- name    : Erdos274.HallRestriction.relIndex_eq_index_of_pComplement
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:29:18.504858+00:00
-- url     : https://prove2.me/theorems/668d7b50-a46b-5a7a-b1b5-c2b7b383ae56
-- title:
--   Hall Restriction: rel Index eq index of p Complement
-- statement:
--   **Lemma H (1)** for a `p`-complement: if `K` is a `p′`-group of `p`-power
--   index and `p ∤ [G:X]`, then `[K : K ⊓ X] = [G : X]`.
--
--   Source: https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/KnownCases/Solvable/HallRestriction.lean#L119-L133
-- source:
--   https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/KnownCases/Solvable/HallRestriction.lean#L119-L133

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

theorem Erdos274.HallRestriction.relIndex_eq_index_of_pComplement [Finite G] {p n : ℕ} (hp : p.Prime)
    {K X : Subgroup G} (hK : ¬ p ∣ Nat.card K) (hKi : K.index = p ^ n)
    (hX : ¬ p ∣ X.index) : X.relIndex K = X.index := by sorry
