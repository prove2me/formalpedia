-- Prove2me | Theorems.hex_48.hex_dc.Thm_Auto_aux_realRescaled_fourier
-- name    : Auto.aux_realRescaled_fourier
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:35:03.683791+00:00
-- url     : https://prove2.me/theorems/48dcc4e4-2831-4027-bbdf-906fb23ab8b7
-- title:
--   Auto: aux real Rescaled fourier
-- statement:
--   Auxiliary scaling identity for the Fourier-support part of
--   `integralFct` (Lemma `Auto.integralFct`).
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/BumpFunctions.lean#L915-L950
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/BumpFunctions.lean#L915-L950

module
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set
open scoped BigOperators FourierTransform Real RealInnerProductSpace
noncomputable section

theorem Auto.aux_realRescaled_fourier (t : ℝ) (ht : 0 < t) (f : ℝ → ℝ) (xi : ℝ) :
    FourierTransform.fourier (fun x : ℝ => (aux_bf_realRescaled t f x : ℂ)) xi =
      FourierTransform.fourier (fun x : ℝ => (f x : ℂ)) (t * xi) := by sorry
