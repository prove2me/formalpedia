-- Prove2me | Theorems.hex_54.hex_f8.Thm_Auto_fourierTransformWindow
-- name    : Auto.fourierTransformWindow
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T23:33:38.344451+00:00
-- url     : https://prove2.me/theorems/54f839e9-849f-5ef8-8b35-8742b0cb62ea
-- title:
--   Auto: fourier Transform Window
-- statement:
--   **Lemma.**
--
--   Let $a\in A$. Then for any $j\in \mathbb{Z}$,
--
--   $$
--   \mathcal F({\phi}_{0,a(j-1)}-{\phi}_{1,a(j)})^2=
--   (\widehat{{\phi}_{0,a(j-1)}})^2-(\widehat{{\phi}_{0,a(j)}})^2.
--   $$
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/OnDiagonalOffDiagonal.lean#L2063-L2120
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/OnDiagonalOffDiagonal.lean#L2063-L2120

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

theorem Auto.fourierTransformWindow (a : ℤ → ℝ) (ha : SpacedSequence a)
    (phi0 phi1 : SchwartzMap ℝ ℝ) (hpair : uniPair phi0 phi1)
    (j : ℤ) (xi : ℝ) :
    FourierTransform.fourier
        (fun x : ℝ =>
          (aux_windowRescale phi0 (a (j - 1)) x - aux_windowRescale phi1 (a j) x : ℂ)) xi ^ 2 =
      FourierTransform.fourier
          (fun x : ℝ => (aux_windowRescale phi0 (a (j - 1)) x : ℂ)) xi ^ 2 -
        FourierTransform.fourier
          (fun x : ℝ => (aux_windowRescale phi0 (a j) x : ℂ)) xi ^ 2 := by sorry
