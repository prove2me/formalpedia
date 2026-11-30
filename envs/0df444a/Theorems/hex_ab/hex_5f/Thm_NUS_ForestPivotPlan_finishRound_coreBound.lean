-- Prove2me | Theorems.hex_ab.hex_5f.Thm_NUS_ForestPivotPlan_finishRound_coreBound
-- name    : NUS.ForestPivotPlan.finishRound_coreBound
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T03:27:22.008822+00:00
-- url     : https://prove2.me/theorems/ab5fc597-4d7b-48ba-977c-bed8788ffe8b
-- title:
--   Forest Pivot Plan: finish Round core Bound
-- statement:
--   The Forest Pivot Plan construction uses the finish Round core Bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/xinjiegit/ben_27_formalization/blob/f70352964007662e97a810c880abbfea1e2ea262/NUSLean/Compression.lean#L3581-L3583
-- source:
--   https://github.com/xinjiegit/ben_27_formalization/blob/f70352964007662e97a810c880abbfea1e2ea262/NUSLean/Compression.lean#L3581-L3583

import Definitions.hex_2f.hex_c3.Def_NUSLean_CollisionLattice
import Definitions.hex_39.hex_42.Def_NUSLean_CleanRectangle
import Definitions.hex_d2.hex_72.Def_NUSLean_CommonCut
import Definitions.hex_f4.hex_bd.Def_NUSLean_Contraction
import Definitions.hex_64.hex_d4.Def_NUSLean_Compression
set_option autoImplicit false
open NUS
open MinimalNUS
open NUS.ForestPivotPlan
variable {p n : ℕ} {S : MinimalNUS p n} {P : S.Pairing}
variable {C V : Type*} [Fintype C] [DecidableEq C] [Fintype V] [DecidableEq V]
variable {st : CompressionState S P C V} {R : ℤ}

theorem NUS.ForestPivotPlan.finishRound_coreBound (plan : ForestPivotPlan st R) (L : ℕ) {M : ℤ}
    (hM : plan.contract.CoreBound M) : plan.finishRound L |>.CoreBound (M + 1) := by sorry
