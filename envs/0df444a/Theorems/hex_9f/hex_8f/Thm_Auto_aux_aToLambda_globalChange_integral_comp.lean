-- Prove2me | Theorems.hex_9f.hex_8f.Thm_Auto_aux_aToLambda_globalChange_integral_comp
-- name    : Auto.aux_aToLambda.globalChange_integral_comp
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T09:13:38.370269+00:00
-- url     : https://prove2.me/theorems/9f8f4949-4f62-5d98-8cbd-4c6ac1b3601e
-- title:
--   aux a To Lambda: global Change integral comp
-- statement:
--   The aux a To Lambda construction uses the global Change integral comp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/AToLambda.lean#L444-L456
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/AToLambda.lean#L444-L456

module
public import Definitions.hex_32.hex_77.Def_LeanNct_Auto_Reduction_TwistedAverages
public import Definitions.hex_f7.hex_10.Def_LeanNct_Auto_Preliminaries_MKernels
public import Definitions.hex_3f.hex_bb.Def_LeanNct_Auto_Reduction_AToLambda
set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open scoped BigOperators ENNReal
noncomputable section
open Auto.aux_aToLambda
variable {n : ℕ}

theorem Auto.aux_aToLambda.globalChange_integral_comp (d : ℕ)
    (g : RealVector (d + 1) × (ℝ × ℝ) → ℝ)
    (hg : Integrable g) :
    (∫ q, g (globalChange d q)) = ∫ q, g q := by sorry
