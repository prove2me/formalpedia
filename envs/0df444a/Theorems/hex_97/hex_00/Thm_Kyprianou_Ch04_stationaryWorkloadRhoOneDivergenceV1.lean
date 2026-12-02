-- Prove2me | Theorems.hex_97.hex_00.Thm_Kyprianou_Ch04_stationaryWorkloadRhoOneDivergenceV1
-- name    : Kyprianou.Ch04.stationaryWorkloadRhoOneDivergenceV1
-- status  : Open
-- author  : @pageman
-- created : 2026-12-01T11:12:20.857806+00:00
-- url     : https://prove2.me/theorems/9700a25c-1976-532b-8db9-9bcac8066ad8
-- title:
--   Theorem 4.10 boundary case: workload divergence at unit load rho = 1 (isolated from stationaryWorkloadGeometricConvolution)
-- statement:
--   For a spectrally negative Levy process of bounded variation with positive drift, at unit load rho = 1 the reflected workload W_t tends to infinity for almost every sample path, for every initial workload w >= 0. This is the rho = 1 boundary obligation of Kyprianou Theorem 4.10 as packaged in stationaryWorkloadGeometricConvolution (V2 splits the transient regime at 1 < rho instead).
-- source:
--   Kyprianou (2006), Fluctuations of Levy Processes, Theorem 4.10; child of Kyprianou.Ch04.stationaryWorkloadGeometricConvolution

import Mathlib
import Mathlib.MeasureTheory.Group.Convolution
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
open MeasureTheory AvramDividend.Classical Filter
open scoped NNReal ENNReal
set_option autoImplicit false

namespace Kyprianou.Ch04
/-- Theorem 4.10 boundary case isolated from `stationaryWorkloadGeometricConvolution`:
pathwise divergence of the workload at unit load `rho = 1`. -/
theorem stationaryWorkloadRhoOneDivergenceV1
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega)
    (F : Filtration NNReal (inferInstance : MeasurableSpace Omega))
    (L : AvramDividend.Classical.SpectrallyNegativeLevy P F)
    (hBV : L.BoundedVariation)
    (hd : 0 < L.drift) :
    let rho : ENNReal :=
      (∫⁻ y : Real, ENNReal.ofReal (-y) ∂L.ν) /
        ENNReal.ofReal L.drift
    rho = 1 →
      ∀ w : Real, 0 ≤ w →
        let supX : NNReal → Omega → Real := fun t omega =>
          sSup ((fun s : NNReal => L.X s omega) '' Set.Iic t)
        let W : NNReal → Omega → Real := fun t omega =>
          max w (supX t omega) - L.X t omega
        ∀ᵐ omega : Omega ∂P,
          Tendsto (fun t : NNReal => W t omega) atTop atTop := by
  sorry
end Kyprianou.Ch04
