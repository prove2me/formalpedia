-- Prove2me | Theorems.hex_7e.hex_c8.Thm_Erdos274_SevenJoin_false_of_covering
-- name    : Erdos274.SevenJoin.false_of_covering
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:00:25.325843+00:00
-- url     : https://prove2.me/theorems/7ec8ad7e-9f8a-479d-b434-fc8cb2bc22f7
-- title:
--   Seven Join: false of covering
-- statement:
--   **No exact covering realises the `p = 7` residual of step 4.**
--
--   The hypotheses are the setting and the group-theoretic inputs proved in
--   `SevenCB`, `Chamber`, and `ExactEight`:
--   * the primes of `|G|` are at most `7`, the non-universal parts have distinct
--     indices, and there is one;
--   * **(CB)**: a non-universal local index is divisible by `7`, `2^{ord₇ 2}`,
--     `3^{ord₇ 3}` or `5^{ord₇ 5}`;
--   * **the chamber lemmas**: a part sharing an `F`-coset with an exact-7 or an
--     exact-8 part has `7 ∣ ℓ` or `2^{ord₇ 2} ∣ ℓ`, and exact-7 and exact-8 parts
--     share no `F`-coset.
--
--   The exact-8 index is `2^{ord₇ 2}`, not a literal: it is the index of the
--   primitive `𝔽₂[C₇]`-module.
--
--   Source: https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/KnownCases/Solvable/SevenJoin.lean#L121-L275
-- source:
--   https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/KnownCases/Solvable/SevenJoin.lean#L121-L275

module
public import Definitions.hex_93.hex_97.Def_Erdos274_KnownCases_Solvable_SevenInstance
public import Definitions.hex_61.hex_1f.Def_Erdos274_KnownCases_Solvable_DivisorWeight
public import Definitions.hex_f5.hex_8a.Def_Erdos274_KnownCases_Solvable_CoveringWeights
public import Definitions.hex_b6.hex_17.Def_Erdos274_KnownCases_Solvable_QuotientShadow_Basic
public import Mathlib.Tactic.NormNum.Prime
public import Definitions.hex_36.hex_4d.Def_Erdos274_KnownCases_Solvable_SevenJoin
set_option autoImplicit true
@[expose] public section
public section
open Erdos274
open Erdos274.SevenJoin
open Set QuotientShadow ExpWeight ApexCharging DivisorWeight
open scoped ENNReal NNReal Pointwise
universe u v
variable {G : Type u} [Group G] [Fintype G] {κ : Type v} [Fintype κ]
  (C : Group.ExactCovering G κ) (F : Subgroup G)

theorem Erdos274.SevenJoin.false_of_covering [Group.IsSolvable G] [F.Normal]
    (hG : ∀ p, p.Prime → p ∣ Nat.card G → p ≤ 7)
    (hdist : Set.InjOn (fun j ↦ (C.parts j).index) (nonUniv C F))
    (hne : (nonUniv C F).Nonempty)
    (hCB : ∀ j ∈ nonUniv C F, 7 ∣ loc C F j ∨ 2 ^ orderOf (2 : ZMod 7) ∣ loc C F j ∨
      3 ^ orderOf (3 : ZMod 7) ∣ loc C F j ∨ 5 ^ orderOf (5 : ZMod 7) ∣ loc C F j)
    (hch : ∀ j k, (loc C F j = 7 ∨ loc C F j = 2 ^ orderOf (2 : ZMod 7)) →
      ∀ δ ∈ shadow C F j, δ ∈ shadow C F k →
        7 ∣ loc C F k ∨ 2 ^ orderOf (2 : ZMod 7) ∣ loc C F k)
    (hsep : ∀ j k, loc C F j = 7 → loc C F k = 2 ^ orderOf (2 : ZMod 7) →
      Disjoint (shadow C F j) (shadow C F k)) : False := by sorry
