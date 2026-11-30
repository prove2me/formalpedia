-- Prove2me | Theorems.hex_5f.hex_f3.Thm_Auto_prefixWeight_succ
-- name    : Auto.prefixWeight_succ
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:20:54.388397+00:00
-- url     : https://prove2.me/theorems/5ff3fc00-d7ab-5c6d-bd04-4a505c72d71b
-- title:
--   Auto: prefix Weight succ
-- statement:
--   The Auto construction uses the prefix Weight succ property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/RealToErgodic.lean#L1693-L1703
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/RealToErgodic.lean#L1693-L1703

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

theorem Auto.prefixWeight_succ (m k : ℕ) (hk : k + 1 ≤ m + 2) :
    prefixWeight (m + 2) (k + 1) hk =
      2 ^ (m + 1) + prefixWeight (m + 1) k (by omega) := by sorry
