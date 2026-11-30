-- Prove2me | Theorems.hex_ad.hex_19.Thm_Auto_constantPhiThreeDerivative
-- name    : Auto.constantPhiThreeDerivative
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T20:55:47.22716+00:00
-- url     : https://prove2.me/theorems/ad1966f8-ed8c-5a10-b733-f2a6b614a168
-- title:
--   Auto: constant Phi Three Derivative
-- statement:
--   **Lemma (constant $C_{\text{lem:abs\_deriv\_ft\_phi3\_le},m}$).**
--
--   For $m=0$,
--
--   $$
--   C_{\text{lem:abs\_deriv\_ft\_phi3\_le},0}=2^2.
--   $$
--
--   For $m=1$,
--
--   $$
--   C_{\text{lem:abs\_deriv\_ft\_phi3\_le},1}<2^{20}.
--   $$
--
--   For $m=2$,
--
--   $$
--   C_{\text{lem:abs\_deriv\_ft\_phi3\_le},2}<2^{37}.
--   $$
--
--   For $m=3$,
--
--   $$
--   C_{\text{lem:abs\_deriv\_ft\_phi3\_le},3}<2^{41}.
--   $$
--
--   See also `Auto.absDerivFourierPhiThreeLe`.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/SmoothingDecomposition.lean#L3107-L3112
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/SmoothingDecomposition.lean#L3107-L3112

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

theorem Auto.constantPhiThreeDerivative :
    C_absDerivFourierPhiThreeLe 0 = (2 : ℝ) ^ 2 ∧
    C_absDerivFourierPhiThreeLe 1 < (2 : ℝ) ^ 20 ∧
    C_absDerivFourierPhiThreeLe 2 < (2 : ℝ) ^ 37 ∧
    C_absDerivFourierPhiThreeLe 3 < (2 : ℝ) ^ 41 := by sorry
