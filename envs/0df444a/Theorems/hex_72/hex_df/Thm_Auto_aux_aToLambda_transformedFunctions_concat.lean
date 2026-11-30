-- Prove2me | Theorems.hex_72.hex_df.Thm_Auto_aux_aToLambda_transformedFunctions_concat
-- name    : Auto.aux_aToLambda.transformedFunctions_concat
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T09:11:14.077799+00:00
-- url     : https://prove2.me/theorems/72df9709-f0a3-57bd-9ea7-4f0e7ececfcc
-- title:
--   aux a To Lambda: transformed Functions concat
-- statement:
--   The aux a To Lambda construction uses the transformed Functions concat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/AToLambda.lean#L292-L302
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/AToLambda.lean#L292-L302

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

theorem Auto.aux_aToLambda.transformedFunctions_concat {d : ℕ}
    (f : Fin (d + 1) → SchwartzMap (EuclideanSpace ℝ (Fin (d + 1))) ℝ)
    (i : Fin (d + 1)) (r : ℝ) (x : RealVector (d + 1)) :
    transformedFunctions f i
      (concatVector (d + 1) 1 (by omega) (fun _ : Fin 1 => r) (eraseVector i x)) =
      f i (WithLp.toLp 2 (-x + (r + coordinateSum x) • Pi.single i (1 : ℝ))) := by sorry
