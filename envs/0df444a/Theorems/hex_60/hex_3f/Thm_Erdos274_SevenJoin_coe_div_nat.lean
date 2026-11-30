-- Prove2me | Theorems.hex_60.hex_3f.Thm_Erdos274_SevenJoin_coe_div_nat
-- name    : Erdos274.SevenJoin.coe_div_nat
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:11:11.341269+00:00
-- url     : https://prove2.me/theorems/603f2363-137c-56f4-9f6e-3ac44bd46a36
-- title:
--   Seven Join: coe div nat
-- statement:
--   The Seven Join construction uses the coe div nat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/KnownCases/Solvable/CoveringWeights.lean#L106-L109
-- source:
--   https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/KnownCases/Solvable/CoveringWeights.lean#L106-L109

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

theorem Erdos274.SevenJoin.coe_div_nat (N n : ℕ) (hn : n ≠ 0) :
    ((((N : ℝ≥0) / n : ℝ≥0)) : ℝ≥0∞) = (N : ℝ≥0∞) / n := by sorry
