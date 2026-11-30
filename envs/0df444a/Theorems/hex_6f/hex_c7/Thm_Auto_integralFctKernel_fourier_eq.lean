-- Prove2me | Theorems.hex_6f.hex_c7.Thm_Auto_integralFctKernel_fourier_eq
-- name    : Auto.integralFctKernel_fourier_eq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T20:11:14.307395+00:00
-- url     : https://prove2.me/theorems/6fc7434d-e48c-5e68-a71c-569ced350c00
-- title:
--   Auto: integral Fct Kernel fourier eq
-- statement:
--   The Fourier transform of the compact scale-integrated tensor kernel.
--   This explicit form makes the cancellation on the diagonal available to the
--   short-variation estimates.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/BumpFunctions.lean#L1865-L1873
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/BumpFunctions.lean#L1865-L1873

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

theorem Auto.integralFctKernel_fourier_eq (psi : SchwartzMap ℝ ℝ) :
    FourierTransform.fourier
      (fun u : EuclideanSpace ℝ (Fin 2) =>
        (integralFctKernel (fun x => psi x) u : ℂ)) =
      fun xi => ∫ t : ℝ in Icc (1 : ℝ) 2,
        FourierTransform.fourier (fun x : ℝ => (psi x : ℂ)) (t * xi 0) *
          FourierTransform.fourier (fun x : ℝ => (psi x : ℂ)) (t * xi 1) *
            ((t⁻¹ : ℝ) : ℂ) := by sorry
