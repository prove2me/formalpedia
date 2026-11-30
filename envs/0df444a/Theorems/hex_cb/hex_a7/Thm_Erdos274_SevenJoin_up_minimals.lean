-- Prove2me | Theorems.hex_cb.hex_a7.Thm_Erdos274_SevenJoin_up_minimals
-- name    : Erdos274.SevenJoin.up_minimals
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:11:15.05644+00:00
-- url     : https://prove2.me/theorems/cba7f459-27dd-5c75-9ea7-3069015e367e
-- title:
--   Seven Join: up minimals
-- statement:
--   The Seven Join construction uses the up minimals property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/KnownCases/Solvable/SevenJoin.lean#L85-L93
-- source:
--   https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/KnownCases/Solvable/SevenJoin.lean#L85-L93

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
variable {ι : Type*}

theorem Erdos274.SevenJoin.up_minimals (S : Finset (ι → ℕ)) :
    up (minimals S : Set (ι → ℕ)) = up (S : Set (ι → ℕ)) := by sorry
