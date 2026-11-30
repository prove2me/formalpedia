-- Prove2me | Theorems.hex_78.hex_6b.Thm_Erdos274_SevenJoin_head_dvd_index
-- name    : Erdos274.SevenJoin.head_dvd_index
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T13:59:53.080112+00:00
-- url     : https://prove2.me/theorems/786b6efb-b197-44ee-a79d-27edcc637291
-- title:
--   Seven Join: head dvd index
-- statement:
--   The Seven Join construction uses the head dvd index property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/KnownCases/Solvable/CoveringWeights.lean#L80-L81
-- source:
--   https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/KnownCases/Solvable/CoveringWeights.lean#L80-L81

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
variable [F.Normal]

theorem Erdos274.SevenJoin.head_dvd_index (j : κ) : head C F j ∣ F.index := by sorry
