-- Prove2me | Theorems.hex_bd.hex_73.Thm_Auto_sortedPrefix_card
-- name    : Auto.sortedPrefix_card
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:18:22.550129+00:00
-- url     : https://prove2.me/theorems/bd737ea0-a8b3-57a6-8d2f-e91edbe62575
-- title:
--   Auto: sorted Prefix card
-- statement:
--   The Auto construction uses the sorted Prefix card property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/RealToErgodic.lean#L750-L753
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/RealToErgodic.lean#L750-L753

module
public import Definitions.hex_0a.hex_fb.Def_LeanNct_Defs
public import Definitions.hex_32.hex_77.Def_LeanNct_Auto_Reduction_TwistedAverages
public import Definitions.hex_3b.hex_3f.Def_LeanNct_Auto_Reduction_FinalReduction
public import Definitions.hex_90.hex_1e.Def_LeanNct_Auto_Reduction_VariationSeminorms
public import Definitions.hex_c1.hex_9f.Def_LeanNct_Auto_CalderonTransference
public import Definitions.hex_48.hex_21.Def_LeanNct_Auto_MultilinearInterpolation
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Analysis.LocallyConvex.Separation
public import Mathlib.Data.Fin.Tuple.Sort
public import Definitions.hex_a2.hex_9a.Def_LeanNct_Auto_RealToErgodic
set_option autoImplicit true
@[expose] public section
public section
open Auto
universe u
open MeasureTheory Set
open scoped BigOperators ENNReal
noncomputable section

theorem Auto.sortedPrefix_card {J : ℕ} (d : Fin J → ℝ) (m : Fin J) :
    (sortedPrefix d m).card = m.val + 1 := by sorry
