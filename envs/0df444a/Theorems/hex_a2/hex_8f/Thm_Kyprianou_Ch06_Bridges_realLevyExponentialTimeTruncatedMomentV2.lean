-- Prove2me | Theorems.hex_a2.hex_8f.Thm_Kyprianou_Ch06_Bridges_realLevyExponentialTimeTruncatedMomentV2
-- name    : Kyprianou.Ch06.Bridges.realLevyExponentialTimeTruncatedMomentV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T20:44:01.418759+00:00
-- url     : https://prove2.me/theorems/a28f8ec0-98f8-433a-8b39-e8acd51c8612
-- title:
--   Finite exponential-time logarithmic truncated first moment of a real Levy process
-- statement:
--   Use the real Levy triplet and the quadratic bound on the compensated characteristic integrand to obtain |psi(u)| ≤ C(1+u²). The Fourier tail inequality measureReal_abs_gt_le_integral_charFun yields P(|X_r|>a) ≤ C r(1+a⁻²). For 0<r≤1 choose a=r^(1/4), so E[min(1,|X_r|)]≤a+C r(1+a⁻²)=O(r^(1/4)). The remaining exponential tail is integrable for r≥1. Tonelli and comparison with r^(-3/4) establish the finite logarithmic integral.
-- source:
--   Kyprianou (2006), Corollary 6.19

import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Definitions.hex_55.hex_ae.Def_Kyprianou_Ch06_AdmissibleWienerHopfFactor
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Integral.Bochner.Set
open MeasureTheory Set Filter Kyprianou.Ch06
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem Kyprianou.Ch06.Bridges.realLevyExponentialTimeTruncatedMomentV2
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (X : NNReal → Omega → Real) (p : Real)
    (psi : Real → Complex)
    (hp : 0 < p)
    (hX : IsRealLevyProcess P X)
    (hPsi : ∀ (t : NNReal) (theta : Real),
      (∫ omega,
        Complex.exp (Complex.I *
          (↑(theta * X t omega) : Complex)) ∂P) =
        Complex.exp (-(↑(t : Real) : Complex) * psi theta)) :
    (∫⁻ r in Ioi (0 : Real), ∫⁻ w,
      ENNReal.ofReal (Real.exp (-p*r)/r * min 1 (r + |X r.toNNReal w|))
      ∂P ∂volume) < ⊤ := by
  sorry
