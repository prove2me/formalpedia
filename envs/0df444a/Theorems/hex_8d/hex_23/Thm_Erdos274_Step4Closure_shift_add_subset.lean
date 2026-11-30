-- Prove2me | Theorems.hex_8d.hex_23.Thm_Erdos274_Step4Closure_shift_add_subset
-- name    : Erdos274.Step4Closure.shift_add_subset
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:12:41.79807+00:00
-- url     : https://prove2.me/theorems/8d233ae8-fa9f-5a8a-aa09-b322c87d7bda
-- title:
--   Step4 Closure: shift add subset
-- statement:
--   The Step4 Closure construction uses the shift add subset property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/KnownCases/Solvable/Step4Closure.lean#L53-L59
-- source:
--   https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/KnownCases/Solvable/Step4Closure.lean#L53-L59

module
public import Definitions.hex_f5.hex_8a.Def_Erdos274_KnownCases_Solvable_CoveringWeights
public import Definitions.hex_b1.hex_05.Def_Erdos274_Arithmetic_PrimeOrder
public import Definitions.hex_91.hex_d3.Def_Erdos274_KnownCases_Solvable_Step4Closure
set_option autoImplicit true
@[expose] public section
public section
open Erdos274
open Erdos274.Step4Closure
open Set QuotientShadow ExpWeight ApexCharging DivisorWeight SevenJoin PrimeOrder
open scoped ENNReal NNReal
universe u v
variable {ι κ α : Type*} [Fintype ι]
omit [Fintype ι]

theorem Erdos274.Step4Closure.shift_add_subset (H : Set (ι → ℕ)) (e f : ι → ℕ) :
    shift (e + f) (up H) ⊆ shift f (up H) ∩ shift e (up H) := by sorry
