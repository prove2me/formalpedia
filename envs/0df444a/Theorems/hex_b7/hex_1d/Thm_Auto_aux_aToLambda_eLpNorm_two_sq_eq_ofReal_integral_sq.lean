-- Prove2me | Theorems.hex_b7.hex_1d.Thm_Auto_aux_aToLambda_eLpNorm_two_sq_eq_ofReal_integral_sq
-- name    : Auto.aux_aToLambda.eLpNorm_two_sq_eq_ofReal_integral_sq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T09:10:56.739271+00:00
-- url     : https://prove2.me/theorems/b71d5886-f905-5dea-ba10-7229d808e1e5
-- title:
--   aux a To Lambda: e Lp Norm two sq eq of Real integral sq
-- statement:
--   The aux a To Lambda construction uses the e Lp Norm two sq eq of Real integral sq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/AToLambda.lean#L260-L277
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/AToLambda.lean#L260-L277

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

theorem Auto.aux_aToLambda.eLpNorm_two_sq_eq_ofReal_integral_sq {α : Type*} [MeasurableSpace α]
    (μ : Measure α) (g : α → ℝ) (hg : Integrable (fun x => g x ^ 2) μ) :
    eLpNorm g 2 μ ^ 2 = ENNReal.ofReal (∫ x, g x ^ 2 ∂μ) := by sorry
