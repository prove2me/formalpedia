-- Prove2me | Theorems.hex_6b.hex_de.Thm_Erdos274_SevenJoin_card_inf_mul_loc
-- name    : Erdos274.SevenJoin.card_inf_mul_loc
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:10:11.099786+00:00
-- url     : https://prove2.me/theorems/6bdefaae-5bd2-5105-a775-459dfa20ccdb
-- title:
--   Seven Join: card inf mul loc
-- statement:
--   The Seven Join construction uses the card inf mul loc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/KnownCases/Solvable/CoveringWeights.lean#L38-L41
-- source:
--   https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/KnownCases/Solvable/CoveringWeights.lean#L38-L41

module
public import Definitions.hex_61.hex_1f.Def_Erdos274_KnownCases_Solvable_DivisorWeight
public import Definitions.hex_b6.hex_17.Def_Erdos274_KnownCases_Solvable_QuotientShadow_Basic
public import Mathlib.Algebra.BigOperators.Field
public import Definitions.hex_f5.hex_8a.Def_Erdos274_KnownCases_Solvable_CoveringWeights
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
omit [Fintype G]

theorem Erdos274.SevenJoin.card_inf_mul_loc (j : κ) :
    Nat.card (C.parts j ⊓ F : Subgroup G) * loc C F j = Nat.card F := by sorry
