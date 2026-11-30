-- Prove2me | Theorems.hex_98.hex_3c.Thm_Auto_aux_phiThree_iteratedDeriv_factorA_eq
-- name    : Auto.aux_phiThree.iteratedDeriv_factorA_eq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T18:03:36.495131+00:00
-- url     : https://prove2.me/theorems/983c4bf1-792d-4368-848f-35b73314ffaa
-- title:
--   aux phi Three: iterated Deriv factor A eq
-- statement:
--   The aux phi Three construction uses the iterated Deriv factor A eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/SmoothingDecomposition.lean#L2211-L2233
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/SmoothingDecomposition.lean#L2211-L2233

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
open Auto.aux_phiThree

theorem Auto.aux_phiThree.iteratedDeriv_factorA_eq (k : ℤ) (q : ℕ) (hq : q ≠ 0) (x : ℝ) :
    iteratedDeriv q (factorA k) x =
      (↑((2 : ℝ) ^ k) : ℂ) *
        ((2 : ℝ) ^ (-k)) ^ q •
          iteratedDeriv q (FourierTransform.fourier icoC)
            ((2 : ℝ) ^ (-k) * x) := by sorry
