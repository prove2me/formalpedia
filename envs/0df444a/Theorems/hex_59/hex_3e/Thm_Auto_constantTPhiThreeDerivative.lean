-- Prove2me | Theorems.hex_59.hex_3e.Thm_Auto_constantTPhiThreeDerivative
-- name    : Auto.constantTPhiThreeDerivative
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T21:03:33.219278+00:00
-- url     : https://prove2.me/theorems/593e5529-443a-5e36-b751-9c41a1797ca5
-- title:
--   Auto: constant TPhi Three Derivative
-- statement:
--   **Lemma (constant $C_{\text{lem:abs\_deriv\_ft\_Tphi3\_le},m}$).**
--
--   For $m=0$,
--
--   $$
--   C_{\text{lem:abs\_deriv\_ft\_Tphi3\_le},0}<2^{20}.
--   $$
--
--   For $m=1$,
--
--   $$
--   C_{\text{lem:abs\_deriv\_ft\_Tphi3\_le},1}<2^{37}.
--   $$
--
--   For $m=2$,
--
--   $$
--   C_{\text{lem:abs\_deriv\_ft\_Tphi3\_le},2}<2^{41}.
--   $$
--
--   See also `Auto.absDerivFourierTPhiThreeLe`.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/SmoothingDecomposition.lean#L3599-L3604
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/SmoothingDecomposition.lean#L3599-L3604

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

theorem Auto.constantTPhiThreeDerivative :
    C_absDerivFourierTPhiThreeLe 0 < (2 : ℝ) ^ 20 ∧
    C_absDerivFourierTPhiThreeLe 1 < (2 : ℝ) ^ 37 ∧
    C_absDerivFourierTPhiThreeLe 2 < (2 : ℝ) ^ 41 := by sorry
