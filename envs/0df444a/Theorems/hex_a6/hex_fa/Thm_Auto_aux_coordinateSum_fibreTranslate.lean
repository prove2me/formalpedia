-- Prove2me | Theorems.hex_a6.hex_fa.Thm_Auto_aux_coordinateSum_fibreTranslate
-- name    : Auto.aux_coordinateSum_fibreTranslate
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T08:52:08.201971+00:00
-- url     : https://prove2.me/theorems/a6fa45ab-ccbe-5f8a-a6eb-942355ceac9c
-- title:
--   Auto: aux coordinate Sum fibre Translate
-- statement:
--   Auxiliary for Proposition `Auto.cauchySchwarzKernel_memW0`, formalized as
--   `cauchySchwarzAtK_bound`.  It records the coordinate-sum change under
--   `aux_fibreTranslate`.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/MKernels.lean#L2209-L2215
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/MKernels.lean#L2209-L2215

module
public import Definitions.hex_0b.hex_0d.Def_LeanNct_Auto_Preliminaries_KKernels
public import Definitions.hex_f7.hex_10.Def_LeanNct_Auto_Preliminaries_MKernels
set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open scoped BigOperators ENNReal
noncomputable section

theorem Auto.aux_coordinateSum_fibreTranslate (d : ℕ) (j : Fin d) (q : ℝ)
    (p : RealVector d) :
    coordinateSum (aux_fibreTranslate d j q p) = coordinateSum p + q := by sorry
