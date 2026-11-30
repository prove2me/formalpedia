-- Prove2me | Theorems.hex_bd.hex_2a.Thm_Auto_absDerivFourierTPhiThreeLe
-- name    : Auto.absDerivFourierTPhiThreeLe
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T21:03:02.36694+00:00
-- url     : https://prove2.me/theorems/bd2affc8-eb5d-57e1-9c29-dff060d223e6
-- title:
--   Auto: abs Deriv Fourier TPhi Three Le
-- statement:
--   **Lemma.**
--
--   Let $m\in[3)$, $k\in\mathbb{Z}$, and $|\xi|\le1$. Then
--
--   $$
--   |\widehat{T\varphi_{3,k}}^{(m)}(\xi)|
--   \le C_{\text{lem:abs\_deriv\_ft\_Tphi3\_le},m},
--   $$
--
--   where
--
--   $$
--   C_{\text{lem:abs\_deriv\_ft\_Tphi3\_le},m}
--   =mC_{\text{lem:abs\_deriv\_ft\_phi3\_le},m}
--   +C_{\text{lem:abs\_deriv\_ft\_phi3\_le},m+1}.
--   $$
--
--   More explicitly,
--
--   $$
--   C_{\text{lem:abs\_deriv\_ft\_Tphi3\_le},0}=28C_{\text{Universal pair}}+4,
--   $$
--
--   $$
--   C_{\text{lem:abs\_deriv\_ft\_Tphi3\_le},1}=96C_{\text{Universal pair}}^2+168C_{\text{Universal
--   pair}}+90,
--   $$
--
--   and
--
--   $$
--   C_{\text{lem:abs\_deriv\_ft\_Tphi3\_le},2}=81\cdot2^4C_{\text{Universal
--   pair}}^2+263\cdot2\cdot5C_{\text{Universal pair}}+555\cdot2^2.
--   $$
--
--   See also `Auto.absDerivFourierTPhiThreeLe`,
--   `Auto.absDerivFourierPhiThreeLe`,
--   `Auto.uniPair`.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/SmoothingDecomposition.lean#L3523-L3574
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/SmoothingDecomposition.lean#L3523-L3574

module
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
public import Mathlib.MeasureTheory.Function.LpSpace.DomAct.Continuous
public import Definitions.hex_d9.hex_6b.Def_LeanNct_Auto_Reduction_SmoothingDecomposition
set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter Set
open scoped BigOperators FourierTransform Real ENNReal DomAddAct Convolution
noncomputable section

theorem Auto.absDerivFourierTPhiThreeLe (b : windowBasedBumpFunctions) (m : ℕ)
    (hm : m < 3) (k : ℤ) (ξ : ℝ) (hξ : |ξ| ≤ 1) :
    ‖iteratedDeriv m
      (FourierTransform.fourier
        (fun x : ℝ ↦ (aux_sd_T (windowBasedBumpFunctions.phiThree b k) x : ℂ))) ξ‖ ≤
      C_absDerivFourierTPhiThreeLe m := by sorry
