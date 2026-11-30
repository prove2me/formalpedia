-- Prove2me | Theorems.hex_ca.hex_56.Thm_Auto_aux_aToLambda_prismForm_fin_sum
-- name    : Auto.aux_aToLambda_prismForm_fin_sum
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T09:16:48.033663+00:00
-- url     : https://prove2.me/theorems/ca569b5d-a242-5a30-a3ce-404e8e4ea58e
-- title:
--   Auto: aux a To Lambda prism Form fin sum
-- statement:
--   The Auto construction uses the aux a To Lambda prism Form fin sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/AToLambda.lean#L787-L807
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/AToLambda.lean#L787-L807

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
open aux_aToLambda

theorem Auto.aux_aToLambda_prismForm_fin_sum {d J : ℕ}
    (phi : Fin J → SchwartzMap ℝ ℝ)
    (f : Fin (d + 1) → SchwartzMap (EuclideanSpace ℝ (Fin (d + 1))) ℝ) :
    prismForm (d + 1) 1 (by omega) (by omega)
      (fun y ↦ ∑ j, phi j (y.1 0) * phi j (y.2 0))
      (fun i x ↦ transformedFunctions f i x) =
      ∑ j, prismForm (d + 1) 1 (by omega) (by omega)
        (fun y ↦ phi j (y.1 0) * phi j (y.2 0))
        (fun i x ↦ transformedFunctions f i x) := by sorry
