-- Prove2me | Theorems.hex_d4.hex_33.Thm_Auto_aux_aToLambda_coordinate_concat
-- name    : Auto.aux_aToLambda.coordinate_concat
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T09:10:18.824746+00:00
-- url     : https://prove2.me/theorems/d4334fdf-8388-59aa-8cb6-22c9350481b1
-- title:
--   aux a To Lambda: coordinate concat
-- statement:
--   The aux a To Lambda construction uses the coordinate concat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/AToLambda.lean#L237-L258
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/AToLambda.lean#L237-L258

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

theorem Auto.aux_aToLambda.coordinate_concat (d : ℕ) (i : Fin (d + 1))
    (r : ℝ) (x : RealVector (d + 1)) :
    coordinate d i
      (concatVector (d + 1) 1 (by omega) (fun _ : Fin 1 => r) (eraseVector i x)) =
      fun q => if q = i then r + coordinateSum x - x i else -x q := by sorry
