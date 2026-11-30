-- Prove2me | Theorems.hex_ab.hex_4d.Thm_Auto_aux_fourier_sub_euclidean_vanishing
-- name    : Auto.aux_fourier_sub_euclidean_vanishing
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T23:33:23.793908+00:00
-- url     : https://prove2.me/theorems/ab4dcc59-3bc2-5be8-a217-01018cd4474e
-- title:
--   Auto: aux fourier sub euclidean vanishing
-- statement:
--   The Auto construction uses the aux fourier sub euclidean vanishing property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/OnDiagonalOffDiagonal.lean#L1262-L1278
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/OnDiagonalOffDiagonal.lean#L1262-L1278

module
public import Definitions.hex_29.hex_ec.Def_LeanNct_Auto_Reduction_OnDiagonalMainArgument
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
public import Definitions.hex_65.hex_1d.Def_LeanNct_Auto_Reduction_Miscellany
public import Definitions.hex_3e.hex_e1.Def_LeanNct_Auto_Reduction_OnDiagonalOffDiagonal
set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set Filter Topology
open scoped BigOperators ENNReal FourierTransform Real Convolution RealInnerProductSpace
noncomputable section

theorem Auto.aux_fourier_sub_euclidean_vanishing
    (f g : EuclideanSpace ℝ (Fin 2) → ℂ)
    (hf : Integrable f) (hg : Integrable g) (xi : EuclideanSpace ℝ (Fin 2)) :
    FourierTransform.fourier (fun z => f z - g z) xi =
      FourierTransform.fourier f xi - FourierTransform.fourier g xi := by sorry
