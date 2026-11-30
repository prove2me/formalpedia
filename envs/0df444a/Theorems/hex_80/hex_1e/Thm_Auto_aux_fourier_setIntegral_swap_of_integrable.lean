-- Prove2me | Theorems.hex_80.hex_1e.Thm_Auto_aux_fourier_setIntegral_swap_of_integrable
-- name    : Auto.aux_fourier_setIntegral_swap_of_integrable
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:35:09.187531+00:00
-- url     : https://prove2.me/theorems/801e0323-382f-44e2-915a-7dc68e1e2511
-- title:
--   Auto: aux fourier set Integral swap of integrable
-- statement:
--   A version of `aux_fourier_setIntegral_swap` which obtains the harmless
--   Fourier phase integrability from the raw integrability hypothesis.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/BumpFunctions.lean#L1387-L1408
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/BumpFunctions.lean#L1387-L1408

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

theorem Auto.aux_fourier_setIntegral_swap_of_integrable
    {V} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [MeasurableSpace V] [BorelSpace V] [FiniteDimensional ℝ V]
    (k : ℝ → V → ℂ) (a b : ℝ) (xi : V)
    (h : Integrable (fun q : ℝ × V => k q.1 q.2)
      ((volume.restrict (Set.Icc a b)).prod volume)) :
    FourierTransform.fourier (fun u : V => ∫ t in Set.Icc a b, k t u) xi =
      ∫ t in Set.Icc a b, FourierTransform.fourier (k t) xi := by sorry
