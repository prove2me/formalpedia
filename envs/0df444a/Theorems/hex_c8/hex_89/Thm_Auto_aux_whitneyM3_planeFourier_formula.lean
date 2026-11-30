-- Prove2me | Theorems.hex_c8.hex_89.Thm_Auto_aux_whitneyM3_planeFourier_formula
-- name    : Auto.aux_whitneyM3_planeFourier_formula
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T23:59:53.747695+00:00
-- url     : https://prove2.me/theorems/c88923ec-be43-5cb1-8f20-26e2615f4fdc
-- title:
--   Auto: aux whitney M3 plane Fourier formula
-- statement:
--   The Auto construction uses the aux whitney M3 plane Fourier formula property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/OnDiagonalOffDiagonal.lean#L4255-L4274
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/OnDiagonalOffDiagonal.lean#L4255-L4274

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

theorem Auto.aux_whitneyM3_planeFourier_formula
    (K : RealPlane → ℝ) (p f : ℝ → ℝ)
    (hK : MemW0 K) (hp : MemW0 p) (hf : MemW0 f)
    (z : EuclideanSpace ℝ (Fin 2)) :
    aux_planeFourier
      (fun v => K v - (2 * tensorSquare f v - tensorSquare p v)) z =
      aux_planeFourier K z -
        (2 * (FourierTransform.fourier (fun x : ℝ => (f x : ℂ)) (z 0) *
              FourierTransform.fourier (fun x : ℝ => (f x : ℂ)) (z 1)) -
          FourierTransform.fourier (fun x : ℝ => (p x : ℂ)) (z 0) *
            FourierTransform.fourier (fun x : ℝ => (p x : ℂ)) (z 1)) := by sorry
