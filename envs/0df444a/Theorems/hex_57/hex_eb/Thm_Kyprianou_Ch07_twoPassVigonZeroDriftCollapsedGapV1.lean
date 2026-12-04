-- Prove2me | Theorems.hex_57.hex_eb.Thm_Kyprianou_Ch07_twoPassVigonZeroDriftCollapsedGapV1
-- name    : Kyprianou.Ch07.twoPassVigonZeroDriftCollapsedGapV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-04T08:41:07.754028+00:00
-- url     : https://prove2.me/theorems/57eb7089-0d2c-55d7-865c-311cc338d289
-- title:
--   Kyprianou.Ch07.twoPassVigonZeroDriftCollapsedGapV1
-- statement:
--   Automatically extracted helper theorem Kyprianou.Ch07.twoPassVigonZeroDriftCollapsedGapV1 from oversized parent candidate 5db68f0f4134abb9a52e466a08337fa9a3c2d0804a9985397216cb7396f9b2f7.
-- source:
--   candidate-decomposition:03d82d0e-e83b-52d1-a25b-514b63a28390:5db68f0f4134abb9a52e466a08337fa9a3c2d0804a9985397216cb7396f9b2f7

import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Definitions.hex_d8.hex_4e.Def_Kyprianou_Ch06_LevyKhintchineTriple
import Definitions.hex_d0.hex_4a.Def_Kyprianou_Ch05_FirstPassageObservables
open MeasureTheory Filter Set
open scoped NNReal ENNReal
set_option autoImplicit false

theorem Kyprianou.Ch07.twoPassVigonZeroDriftCollapsedGapV1
    (Pi PiNeg : Measure ℝ) (Aplus Aminus : ℝ → ℝ) (c C K : NNReal)
    (e : ℝ) (he : 0 < e) (he1 : e ≤ 1)
    (hc : 0 < c) (hC : 0 < C)
    (hData :
      Measurable Aminus ∧ 0 < Aplus 1 ∧
      (∀ z : ℝ, z ∈ Ioc 0 1 → 0 < Aplus z ∧ Aplus z ≤ Aplus 1) ∧
      (∀ t : ℝ, t ∈ Ioc 0 e → 0 < Aminus t) ∧
      (∀ t : ℝ, t ∈ Ioc 0 e →
        (c : ENNReal) * (∫⁻ z : ℝ in Ioc 0 1, ENNReal.ofReal (z * min t z / Aplus z) ∂PiNeg)
          ≤ ENNReal.ofReal (Aminus t)) ∧
      (∀ t : ℝ, t ∈ Ioc 0 e →
        (∫⁻ z : ℝ in Ico (-1) 0, ENNReal.ofReal ((-z) * min (-z) t) ∂Pi) ≤
          (∫⁻ z : ℝ in Ioc 0 1, ENNReal.ofReal (z * min t z) ∂PiNeg)) ∧
      ENNReal.ofReal (Aplus 1) ≤ (C : ENNReal) *
        ((∫⁻ t : ℝ in Ioc 0 e, ENNReal.ofReal (t^2 / Aminus t) ∂Pi) +
          ENNReal.ofReal e * ((∫⁻ t : ℝ in Ioc e 1, ENNReal.ofReal t ∂Pi) + (K : ENNReal)) / ENNReal.ofReal (Aminus e))) :
    ((c / C : NNReal) : ENNReal) ≤
        (∫⁻ t : ℝ in Ioc 0 e, ENNReal.ofReal (t^2) / (∫⁻ z : ℝ in Ico (-1) 0, ENNReal.ofReal ((-z) * min (-z) t) ∂Pi) ∂Pi) +
        ENNReal.ofReal e * ((∫⁻ t : ℝ in Ioc e 1, ENNReal.ofReal t ∂Pi) + (K : ENNReal)) / (∫⁻ z : ℝ in Ico (-1) 0, ENNReal.ofReal ((-z) * min (-z) e) ∂Pi) := by sorry
