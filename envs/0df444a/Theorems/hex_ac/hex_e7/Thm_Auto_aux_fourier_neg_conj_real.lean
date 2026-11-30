-- Prove2me | Theorems.hex_ac.hex_e7.Thm_Auto_aux_fourier_neg_conj_real
-- name    : Auto.aux_fourier_neg_conj_real
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T23:58:20.636213+00:00
-- url     : https://prove2.me/theorems/ace77c7e-3543-5696-93f2-e7a1add9b91c
-- title:
--   Auto: aux fourier neg conj real
-- statement:
--   The Auto construction uses the aux fourier neg conj real property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/OnDiagonalOffDiagonal.lean#L2849-L2870
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/OnDiagonalOffDiagonal.lean#L2849-L2870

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

theorem Auto.aux_fourier_neg_conj_real (phi : ℝ → ℝ) (w : ℝ) :
    FourierTransform.fourier (fun u => (phi u : ℂ)) (-w) =
      (starRingEnd ℂ) (FourierTransform.fourier (fun u => (phi u : ℂ)) w) := by sorry
