-- Prove2me | Theorems.hex_61.hex_e4.Thm_Auto_aux_raw_approximate_identity_L2
-- name    : Auto.aux_raw_approximate_identity_L2
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:35:55.94256+00:00
-- url     : https://prove2.me/theorems/61e43b37-2e26-4ce2-b114-3eb2712dcaf8
-- title:
--   Auto: aux raw approximate identity L2
-- statement:
--   The Auto construction uses the aux raw approximate identity L2 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/SmoothingDecomposition.lean#L910-L937
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/SmoothingDecomposition.lean#L910-L937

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

theorem Auto.aux_raw_approximate_identity_L2
    (f psi : ℝ → ℝ) (hf : Integrable f) (hfm : Measurable f)
    (hpsi : Integrable psi) (hpsim : Measurable psi)
    (C : ℝ) (hC : ∀ z : ℝ, |f z| ≤ C)
    (hmass : ∫ y : ℝ, psi y = 1)
    (htrans : Tendsto (fun p : ℝ => ∫ x : ℝ, ‖f (x - p) - f x‖)
      (nhds 0) (nhds 0)) :
    Tendsto (fun t : ℝ => eLpNorm (fun x : ℝ =>
      aux_realConvolution f (aux_realRescaled t psi) x - f x) 2 volume)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by sorry
