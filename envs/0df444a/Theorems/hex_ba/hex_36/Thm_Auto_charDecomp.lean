-- Prove2me | Theorems.hex_ba.hex_36.Thm_Auto_charDecomp
-- name    : Auto.charDecomp
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T20:21:56.605452+00:00
-- url     : https://prove2.me/theorems/ba36c09a-d127-598c-a53f-53cfe59294f1
-- title:
--   Auto: char Decomp
-- statement:
--   **Lemma.**
--
--   With $\phi_0,\theta$ defined as in (`eqn:thetadef`), the identity
--
--   $$
--   \mathbf{1}_{[0,1]} = \mathbf{1}_{[0,1]}* \phi_0 +  \sum_{\ell=-\infty}^{-1} \mathbf{1}_{[0,1]} *
--   \theta_{(2^\ell)}
--   $$
--
--   holds in $L^2$.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/SmoothingDecomposition.lean#L995-L1020
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/SmoothingDecomposition.lean#L995-L1020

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

theorem Auto.charDecomp (b : windowBasedBumpFunctions) :
    aux_convergesInL2
      (fun N ↦ fun x ↦
        aux_realConvolution (aux_indicator (Set.Icc 0 1)) (fun y ↦ b.phi0 y) x +
          aux_integerIntervalSum
            (fun ell ↦ aux_realConvolution (aux_indicator (Set.Icc 0 1))
              (aux_realRescaled ((2 : ℝ) ^ ell) (windowBasedBumpFunctions.theta b)))
            (-(N : ℤ)) (-1) x)
      (aux_indicator (Set.Icc 0 1)) := by sorry
