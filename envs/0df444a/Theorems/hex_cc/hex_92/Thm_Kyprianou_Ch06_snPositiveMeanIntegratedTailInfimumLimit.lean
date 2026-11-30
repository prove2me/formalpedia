-- Prove2me | Theorems.hex_cc.hex_92.Thm_Kyprianou_Ch06_snPositiveMeanIntegratedTailInfimumLimit
-- name    : Kyprianou.Ch06.snPositiveMeanIntegratedTailInfimumLimit
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T18:04:27.154129+00:00
-- url     : https://prove2.me/theorems/cc92b30e-4cde-5f1f-a1db-e12d78f48f66
-- title:
--   Positive-mean infimum transform in integrated-tail form
-- statement:
--   For a spectrally negative Levy process of positive finite mean and integrable large negative jumps, the Laplace exponent divided by its argument is the mean plus Gaussian and integrated-tail terms. The finite-horizon infimum transform converges to the corresponding mean-normalised reciprocal.
-- source:
--   Kyprianou (2006), Exercise 6.5 and Chapter 4 infimum transform.

import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Topology.Order.Basic
open MeasureTheory Filter Set AvramDividend.Classical
open scoped NNReal ENNReal Topology
set_option autoImplicit false

namespace Kyprianou.Ch06
theorem snPositiveMeanIntegratedTailInfimumLimit {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (F : Filtration NNReal (inferInstance : MeasurableSpace Omega))
    (L : SpectrallyNegativeLevy P F) (mu : ℝ)
    (hMean : Integrable (L.X 1) P ∧
      (∫ w, L.X 1 w ∂P) = mu ∧ 0 < mu)
    (hLarge : IntegrableOn (fun y : ℝ => y) (Iic (-1 : ℝ)) L.ν) :
    let g := fun t : ℝ => (L.ν (Iio (-t))).toReal
    (L.c + (∫ y in Iic (-1:ℝ),y ∂L.ν) = mu) ∧
    ∀ q : ℝ, 0 < q →
      (L.ψ q / q = mu + L.σ^2*q/2 + (∫ t in Ioi 0,(1-Real.exp (-q*t))*g t)) ∧
      Tendsto (fun t : NNReal => ∫ w,
        Real.exp (q * sInf ((fun s : NNReal => L.X s w) '' Iic t)) ∂P)
        atTop (nhds (mu/(mu+L.σ^2*q/2 + ∫ t in Ioi 0,(1-Real.exp (-q*t))*g t))) := by
  sorry
end Kyprianou.Ch06
