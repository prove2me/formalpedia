-- Prove2me | Theorems.hex_c4.hex_c2.Thm_Auto_permuted_product
-- name    : Auto.permuted_product
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:21:45.190455+00:00
-- url     : https://prove2.me/theorems/c4c2e1da-a889-5c1b-bd3b-6aea72d52036
-- title:
--   Auto: permuted product
-- statement:
--   The Auto construction uses the permuted product property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/RealToErgodic.lean#L1989-L2003
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/RealToErgodic.lean#L1989-L2003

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

theorem Auto.permuted_product {n : ℕ} (π : Equiv.Perm (Fin n))
    (f : Fin n → SchwartzMap (rteRealVector n) ℝ) (x : rteRealVector n) (s : ℝ) :
    (∏ k, permutedSchwartz π f k
        (coordinatePerm π x + s • coordinateAxis k)) =
      ∏ i, f i (x + s • coordinateAxis i) := by sorry
