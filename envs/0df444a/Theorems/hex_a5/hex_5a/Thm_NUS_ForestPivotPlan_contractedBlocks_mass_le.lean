-- Prove2me | Theorems.hex_a5.hex_5a.Thm_NUS_ForestPivotPlan_contractedBlocks_mass_le
-- name    : NUS.ForestPivotPlan.contractedBlocks_mass_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T03:27:12.289135+00:00
-- url     : https://prove2.me/theorems/a55a6f17-1aac-583e-9488-e953680d2b3c
-- title:
--   Forest Pivot Plan: contracted Blocks mass le
-- statement:
--   The Forest Pivot Plan construction uses the contracted Blocks mass le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/xinjiegit/ben_27_formalization/blob/f70352964007662e97a810c880abbfea1e2ea262/NUSLean/Compression.lean#L3381-L3409
-- source:
--   https://github.com/xinjiegit/ben_27_formalization/blob/f70352964007662e97a810c880abbfea1e2ea262/NUSLean/Compression.lean#L3381-L3409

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

theorem NUS.ForestPivotPlan.contractedBlocks_mass_le (plan : ForestPivotPlan st R) :
    plan.contractedBlocks.mass ≤ st.blocks.mass := by sorry
