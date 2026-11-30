-- Prove2me | Theorems.hex_9b.hex_bf.Thm_Auto_coordinatePerm_measurePreserving
-- name    : Auto.coordinatePerm_measurePreserving
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:22:12.501491+00:00
-- url     : https://prove2.me/theorems/9bbfdd17-d0f0-4945-bb1f-d79d10c55acd
-- title:
--   Auto: coordinate Perm measure Preserving
-- statement:
--   The Auto construction uses the coordinate Perm measure Preserving property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/RealToErgodic.lean#L1966-L1968
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/RealToErgodic.lean#L1966-L1968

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
public import Theorems.hex_7d.hex_76.Thm_Auto_aux_aToLambda_coordinatePerm_measurePreserving

set_option autoImplicit true
@[expose] public section
public section
open Auto
universe u
open MeasureTheory Set
open scoped BigOperators ENNReal
noncomputable section

theorem Auto.coordinatePerm_measurePreserving {n : ℕ} (π : Equiv.Perm (Fin n)) :
    MeasurePreserving (coordinatePerm π) volume volume := by sorry
