-- Prove2me | Theorems.hex_d8.hex_1e.Thm_Erdos274_SevenJoin_loc_dvd_card
-- name    : Erdos274.SevenJoin.loc_dvd_card
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T13:50:29.03872+00:00
-- url     : https://prove2.me/theorems/d81ed928-5232-436d-bb76-9c06f29d2b55
-- title:
--   Seven Join: loc dvd card
-- statement:
--   The Seven Join construction uses the loc dvd card property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/KnownCases/Solvable/CoveringWeights.lean#L44-L45
-- source:
--   https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/KnownCases/Solvable/CoveringWeights.lean#L44-L45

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

theorem Erdos274.SevenJoin.loc_dvd_card (j : κ) : loc C F j ∣ Nat.card G := by sorry
