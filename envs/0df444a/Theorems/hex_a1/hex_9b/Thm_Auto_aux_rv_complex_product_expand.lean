-- Prove2me | Theorems.hex_a1.hex_9b.Thm_Auto_aux_rv_complex_product_expand
-- name    : Auto.aux_rv_complex_product_expand
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T02:15:32.879416+00:00
-- url     : https://prove2.me/theorems/a19b20a5-8487-5481-bac7-8416d52a61db
-- title:
--   Auto: aux rv complex product expand
-- statement:
--   The Auto construction uses the aux rv complex product expand property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/RealToErgodic.lean#L4095-L4126
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/RealToErgodic.lean#L4095-L4126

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

theorem Auto.aux_rv_complex_product_expand {n : ℕ} {X : Type*}
    (f : Fin n → X → ℂ) (x : X) :
    ∏ i, f i x =
      ∑ ε : Fin n → Fin 2, aux_rv_complexComponentPhase ε *
        (∏ i, (complexComponent ε f i x : ℂ)) := by sorry
