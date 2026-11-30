-- Prove2me | Theorems.hex_5b.hex_fb.Thm_Auto_aux_fourier_mul_const
-- name    : Auto.aux_fourier_mul_const
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:34:44.815885+00:00
-- url     : https://prove2.me/theorems/5bfb49b5-401d-41f0-b2dd-8a67d8a3bc59
-- title:
--   Auto: aux fourier mul const
-- statement:
--   Multiplication by a scalar commutes with the Fourier integral.  This
--   form is used for the `dt/t` factor in `integralFct`.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/BumpFunctions.lean#L1624-L1634
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/BumpFunctions.lean#L1624-L1634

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

theorem Auto.aux_fourier_mul_const
    {V} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [MeasurableSpace V] [BorelSpace V] [FiniteDimensional ℝ V]
    (f : V → ℂ) (c : ℂ) (xi : V) :
    FourierTransform.fourier (fun u => f u * c) xi =
      FourierTransform.fourier f xi * c := by sorry
