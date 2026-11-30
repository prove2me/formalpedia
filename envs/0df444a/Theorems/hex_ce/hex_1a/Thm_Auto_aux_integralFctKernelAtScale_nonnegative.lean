-- Prove2me | Theorems.hex_ce.hex_1a.Thm_Auto_aux_integralFctKernelAtScale_nonnegative
-- name    : Auto.aux_integralFctKernelAtScale_nonnegative
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:59:42.808809+00:00
-- url     : https://prove2.me/theorems/ce1a65fa-3dac-4415-a2f5-cd57cfb5ec78
-- title:
--   Auto: aux integral Fct Kernel At Scale nonnegative
-- statement:
--   The scale-integrated tensor kernel has nonnegative quadratic forms.  This is
--   the positivity assertion used by `integralFct` (Lemma
--   `Auto.integralFct`).
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/BumpFunctions.lean#L1500-L1565
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/BumpFunctions.lean#L1500-L1565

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
universe u

theorem Auto.aux_integralFctKernelAtScale_nonnegative
    (psi : SchwartzMap ℝ ℝ) (s : ℝ) (hs : 0 < s)
    (f : ℝ → ℝ) (hf : aux_bounded f) :
    0 ≤ ∫ u : EuclideanSpace ℝ (Fin 2),
      f (u 0) * f (u 1) * aux_integralFctKernelAtScale s (fun x => psi x) u := by sorry
