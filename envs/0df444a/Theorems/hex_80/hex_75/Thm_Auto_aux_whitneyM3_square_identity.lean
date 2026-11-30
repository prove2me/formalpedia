-- Prove2me | Theorems.hex_80.hex_75.Thm_Auto_aux_whitneyM3_square_identity
-- name    : Auto.aux_whitneyM3_square_identity
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:00:05.418362+00:00
-- url     : https://prove2.me/theorems/80750cc6-b4d6-530e-b763-1423140815f5
-- title:
--   Auto: aux whitney M3 square identity
-- statement:
--   The Auto construction uses the aux whitney M3 square identity property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/OnDiagonalOffDiagonal.lean#L4329-L4375
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/OnDiagonalOffDiagonal.lean#L4329-L4375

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

theorem Auto.aux_whitneyM3_square_identity
    (a : ℤ → ℝ) (ha : SpacedSequence a)
    (phi0 phi1 psi : SchwartzMap ℝ ℝ) (Psi : WhitneyKernelData)
    (hpsi : ∀ z : ℝ,
      FourierTransform.fourier (fun x : ℝ => (psi x : ℂ)) z ^ 2 =
        2 * (FourierTransform.fourier (fun x : ℝ => (phi0 x : ℂ))
              ((2 : ℝ) ^ (-5 : ℤ) * z) -
          FourierTransform.fourier (fun x : ℝ => (phi1 x : ℂ))
              ((2 : ℝ) ^ (5 : ℤ) * z)) ^ 2 -
          FourierTransform.fourier
            (fun x : EuclideanSpace ℝ (Fin 2) => (Psi.kernel_schwartz x : ℂ))
            (WithLp.toLp 2 ![z, -z]))
    (j : ℤ) (xi : ℝ) :
    aux_fourierReal (aux_windowRescale psi (a j)) xi ^ 2 =
      2 * aux_fourierReal
        (fun x => aux_windowRescale phi0 ((2 : ℝ) ^ (-5 : ℤ) * a j) x -
          aux_windowRescale phi1 ((2 : ℝ) ^ (5 : ℤ) * a j) x) xi ^ 2 -
        aux_fourierPlane (aux_planeRescale (a j) Psi.kernel) (xi, -xi) := by sorry
