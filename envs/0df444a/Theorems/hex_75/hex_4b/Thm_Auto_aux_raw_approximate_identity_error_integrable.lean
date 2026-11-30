-- Prove2me | Theorems.hex_75.hex_4b.Thm_Auto_aux_raw_approximate_identity_error_integrable
-- name    : Auto.aux_raw_approximate_identity_error_integrable
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T18:00:31.011148+00:00
-- url     : https://prove2.me/theorems/754b01fc-fddc-56dc-9e4c-51cb1d4ed46f
-- title:
--   Auto: aux raw approximate identity error integrable
-- statement:
--   The Auto construction uses the aux raw approximate identity error integrable property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/SmoothingDecomposition.lean#L891-L908
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/SmoothingDecomposition.lean#L891-L908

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

theorem Auto.aux_raw_approximate_identity_error_integrable
    (f psi : ℝ → ℝ) (hf : Integrable f) (hfm : Measurable f)
    (hpsi : Integrable psi) (hpsim : Measurable psi)
    (C : ℝ) (hC : ∀ z : ℝ, |f z| ≤ C)
    (hmass : ∫ y : ℝ, psi y = 1)
    (t : ℝ) (ht : 0 < t) :
    Integrable (fun x : ℝ =>
      aux_realConvolution f (aux_realRescaled t psi) x - f x) := by sorry
