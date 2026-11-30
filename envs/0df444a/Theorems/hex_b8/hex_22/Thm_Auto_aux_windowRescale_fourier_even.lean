-- Prove2me | Theorems.hex_b8.hex_22.Thm_Auto_aux_windowRescale_fourier_even
-- name    : Auto.aux_windowRescale_fourier_even
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T23:33:46.465874+00:00
-- url     : https://prove2.me/theorems/b8226c5f-2dac-585f-81cb-d6a918002f78
-- title:
--   Auto: aux window Rescale fourier even
-- statement:
--   The Auto construction uses the aux window Rescale fourier even property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/OnDiagonalOffDiagonal.lean#L2872-L2881
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/OnDiagonalOffDiagonal.lean#L2872-L2881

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

theorem Auto.aux_windowRescale_fourier_even (phi : SchwartzMap ℝ ℝ)
    (hwin : cnWindow C_uniPair N_uniPair phi) {t : ℝ} (ht : 0 < t) (xi : ℝ) :
    FourierTransform.fourier (fun x : ℝ => (aux_windowRescale phi t x : ℂ)) (-xi) =
      FourierTransform.fourier (fun x : ℝ => (aux_windowRescale phi t x : ℂ)) xi := by sorry
