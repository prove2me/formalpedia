-- Prove2me | Theorems.hex_c0.hex_b6.Thm_Auto_coordinatePerm_symm_translate
-- name    : Auto.coordinatePerm_symm_translate
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:22:18.00253+00:00
-- url     : https://prove2.me/theorems/c0b63582-9f60-47a8-b7e6-b148862a1d3b
-- title:
--   Auto: coordinate Perm symm translate
-- statement:
--   The Auto construction uses the coordinate Perm symm translate property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/RealToErgodic.lean#L1960-L1964
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/RealToErgodic.lean#L1960-L1964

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

theorem Auto.coordinatePerm_symm_translate {n : ℕ} (π : Equiv.Perm (Fin n))
    (x : rteRealVector n) (s : ℝ) (i : Fin n) :
    (coordinatePerm π).symm (coordinatePerm π x + s • coordinateAxis i) =
      x + s • coordinateAxis (π.symm i) := by sorry
