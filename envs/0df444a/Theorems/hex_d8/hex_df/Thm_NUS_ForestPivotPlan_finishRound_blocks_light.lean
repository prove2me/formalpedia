-- Prove2me | Theorems.hex_d8.hex_df.Thm_NUS_ForestPivotPlan_finishRound_blocks_light
-- name    : NUS.ForestPivotPlan.finishRound_blocks_light
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T03:27:18.468166+00:00
-- url     : https://prove2.me/theorems/d8df8edf-6e17-5cf2-a38e-c2a23dcd3ab7
-- title:
--   Forest Pivot Plan: finish Round blocks light
-- statement:
--   The Forest Pivot Plan construction uses the finish Round blocks light property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/xinjiegit/ben_27_formalization/blob/f70352964007662e97a810c880abbfea1e2ea262/NUSLean/Compression.lean#L3585-L3588
-- source:
--   https://github.com/xinjiegit/ben_27_formalization/blob/f70352964007662e97a810c880abbfea1e2ea262/NUSLean/Compression.lean#L3585-L3588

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

theorem NUS.ForestPivotPlan.finishRound_blocks_light (plan : ForestPivotPlan st R) (L : ℕ)
    (v : {v : plan.Roots // v ∉ plan.contract.blocks.heavy L}) :
    ((plan.finishRound L).blocks.block v).card < L := by sorry
