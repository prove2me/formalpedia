-- Prove2me | Theorems.hex_d5.hex_e2.Thm_Auto_twistedAverageAtScale_eq_zero_of_component_eq_zero
-- name    : Auto.twistedAverageAtScale_eq_zero_of_component_eq_zero
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:22:21.159152+00:00
-- url     : https://prove2.me/theorems/d5e20743-c6b6-5677-a63c-84989338bc7f
-- title:
--   Auto: twisted Average At Scale eq zero of component eq zero
-- statement:
--   The Auto construction uses the twisted Average At Scale eq zero of component eq zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/RealToErgodic.lean#L2101-L2119
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/RealToErgodic.lean#L2101-L2119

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

theorem Auto.twistedAverageAtScale_eq_zero_of_component_eq_zero {n : ℕ}
    (t : ℝ) (χ : ℝ → ℝ) (f : Fin n → rteRealVector n → ℝ)
    (i : Fin n) (hfi : f i = 0) :
    Auto.rteTwistedAverageAtScale t χ f = 0 := by sorry
