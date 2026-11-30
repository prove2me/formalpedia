-- Prove2me | Theorems.hex_58.hex_52.Thm_Auto_endpointEnergy_eq_zero_of_component_eq_zero
-- name    : Auto.endpointEnergy_eq_zero_of_component_eq_zero
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:22:50.31504+00:00
-- url     : https://prove2.me/theorems/58522bbb-5f21-4742-87f9-34ac312aebc0
-- title:
--   Auto: endpoint Energy eq zero of component eq zero
-- statement:
--   The Auto construction uses the endpoint Energy eq zero of component eq zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/RealToErgodic.lean#L2121-L2128
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/RealToErgodic.lean#L2121-L2128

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

theorem Auto.endpointEnergy_eq_zero_of_component_eq_zero {n : ℕ}
    (J : ℕ) (t : Fin (J + 1) → ℝ) (χ : ℝ → ℝ)
    (f : Fin n → rteRealVector n → ℝ) (i : Fin n) (hfi : f i = 0) :
    endpointEnergy J t χ f = 0 := by sorry
