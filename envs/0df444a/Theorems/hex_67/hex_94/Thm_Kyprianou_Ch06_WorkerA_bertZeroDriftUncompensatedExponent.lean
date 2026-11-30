-- Prove2me | Theorems.hex_67.hex_94.Thm_Kyprianou_Ch06_WorkerA_bertZeroDriftUncompensatedExponent
-- name    : Kyprianou.Ch06.WorkerA.bertZeroDriftUncompensatedExponent
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T11:31:14.909192+00:00
-- url     : https://prove2.me/theorems/67945a00-068f-580f-b3ef-f99ac907b357
-- title:
--   Zero physical drift bounded variation uncompensated characteristic exponent
-- statement:
--   For a bounded variation Lévy triplet with zero Gaussian variance and zero physical drift, the uncompensated Fourier jump integrand is integrable and its integral equals the characteristic exponent.
-- source:
--   Kyprianou (2006), Chapter 4 bounded variation; Maller (2018), zero-drift regularity.

import Definitions.hex_87.hex_70.Def_Kyprianou_Ch01_LevyTripletExponent
import Theorems.hex_32.hex_53.Thm_ProbabilityTheory_integrable_levyCompensatedIntegrand
import Theorems.hex_75.hex_31.Thm_Kyprianou_Ch05_bvMinAbsIntegrableV1
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.Ring
open MeasureTheory ProbabilityTheory Complex Set
open scoped NNReal ENNReal
set_option autoImplicit false

theorem Kyprianou.Ch06.WorkerA.bertZeroDriftUncompensatedExponent (b : Real) (nu : Measure Real)
    (hnu : IsLevyMeasure nu)
    (hBV : (∫⁻ x in Ioo (-1 : Real) 1, ENNReal.ofReal |x| ∂nu) < ⊤)
    (hD : b = ∫ x in Ioo (-1 : Real) 1, x ∂nu) (q : Real) :
    Integrable (fun x : Real => Complex.exp (I * ((q*x : Real) : Complex)) - 1) nu ∧
    Kyprianou.Ch01.levyTripleExponent ⟨b,0,nu,hnu⟩ q =
      ∫ x, (Complex.exp (I * ((q*x : Real) : Complex)) - 1) ∂nu := by
  sorry
