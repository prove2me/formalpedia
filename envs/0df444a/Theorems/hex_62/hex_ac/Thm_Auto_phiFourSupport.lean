-- Prove2me | Theorems.hex_62.hex_ac.Thm_Auto_phiFourSupport
-- name    : Auto.phiFourSupport
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T10:01:26.626369+00:00
-- url     : https://prove2.me/theorems/62ac9886-f80b-5e8d-bc07-11a159e812a2
-- title:
--   Auto: phi Four Support
-- statement:
--   **Lemma.**
--
--   We have
--
--   (a) $\textup{supp}(\widehat{\varphi_{4,k}})
--   \subset  [-1,-2^{-2}]\cup [2^{-2},1]$\\
--
--   (b) $\textup{supp}(\widehat{T\varphi_{4,k}})
--   \subset  [-1,-2^{-2}]\cup [2^{-2},1]$
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/SmoothingDecomposition.lean#L4607-L4647
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/SmoothingDecomposition.lean#L4607-L4647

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

theorem Auto.phiFourSupport (b : windowBasedBumpFunctions) (k : ℤ) :
    Function.support (FourierTransform.fourier
      (fun x : ℝ ↦ (windowBasedBumpFunctions.phiFour b k x : ℂ))) ⊆
        aux_frequencyAnnulus ∧
    Function.support (FourierTransform.fourier
      (fun x : ℝ ↦ (aux_sd_T (windowBasedBumpFunctions.phiFour b k) x : ℂ))) ⊆
        aux_frequencyAnnulus := by sorry
