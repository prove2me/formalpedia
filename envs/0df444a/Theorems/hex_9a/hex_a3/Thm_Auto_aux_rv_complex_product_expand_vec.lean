-- Prove2me | Theorems.hex_9a.hex_a3.Thm_Auto_aux_rv_complex_product_expand_vec
-- name    : Auto.aux_rv_complex_product_expand_vec
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:25:51.547196+00:00
-- url     : https://prove2.me/theorems/9aa38750-5590-4329-b72e-5db154247119
-- title:
--   Auto: aux rv complex product expand vec
-- statement:
--   The Auto construction uses the aux rv complex product expand vec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/RealToErgodic.lean#L4128-L4154
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/RealToErgodic.lean#L4128-L4154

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

theorem Auto.aux_rv_complex_product_expand_vec {n : ℕ} (g : Fin n → ℂ) :
    ∏ i, g i =
      ∑ ε : Fin n → Fin 2, aux_rv_complexComponentPhase ε *
        ∏ i, (if ε i = 0 then (g i).re else (g i).im : ℂ) := by sorry
