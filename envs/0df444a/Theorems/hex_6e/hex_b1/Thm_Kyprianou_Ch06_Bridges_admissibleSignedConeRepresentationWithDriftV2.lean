-- Prove2me | Theorems.hex_6e.hex_b1.Thm_Kyprianou_Ch06_Bridges_admissibleSignedConeRepresentationWithDriftV2
-- name    : Kyprianou.Ch06.Bridges.admissibleSignedConeRepresentationWithDriftV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T20:58:03.382892+00:00
-- url     : https://prove2.me/theorems/6eb1e0f8-7423-58c0-881d-869c254802e3
-- title:
--   Signed cone Lévy representation of a characteristic convolution-divisible admissible factor
-- statement:
--   Construct a single signed cone representation from the characteristic convolution roots. The proved finite iid sum law transfers the half-line support to each root. For positive integers n, weight the root law by n(1-exp(-time)) and n(1-exp(-abs position)), and push both to the compact square [0,1]² using exp(-time), exp(-abs position). Their total masses are bounded by the proved logarithmic root mass bound. Extract a common weak cluster point of the pair using compactness. The weighted measures satisfy the compatibility relation (1-w)A=(1-v)B, which passes to the limits. For a,b>0 the continuous divided differences (1-v^a)/(1-v) with endpoint value a yield the Laplace exponent; as a,b decrease to zero, no mass can lie at v=0 or w=0. The two corner atoms give nonnegative drift coefficients. Recover the Lévy measure off the corner by dividing A+B by 2-v-w and pushing back by the negative logarithms, with the spatial sign restored. The same argument with complex a,b of positive real part, followed by dominated convergence to the imaginary axes, yields the characteristic formula. The nonnegative real Laplace exponent of the jump measure yields the two marginal bounds.
-- source:
--   Kyprianou (2006), Corollary 6.19

import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Definitions.hex_55.hex_ae.Def_Kyprianou_Ch06_AdmissibleWienerHopfFactor
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Integral.Bochner.Set
open MeasureTheory Set Filter Kyprianou.Ch06
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem Kyprianou.Ch06.Bridges.admissibleSignedConeRepresentationWithDriftV2 (positive : Bool) (mu : Measure (NNReal × Real))
    (h : IsAdmissibleWienerHopfFactor positive mu) :
    ∃ (d b : Real) (J : Measure (NNReal × Real)),
      0 ≤ d ∧ 0 ≤ b ∧ J {(0,0)} = 0 ∧
      J {z | if positive then z.2 < 0 else 0 < z.2} = 0 ∧
      Integrable (fun z => min 1 ((z.1 : Real) + |z.2|)) J ∧
      (∀ v t : Real, Integrable (fun z => Complex.exp (Complex.I *
        (↑(v*(z.1 : Real)+t*z.2) : Complex))-1) J) ∧
      (∀ s : Real, 0 ≤ s →
        (∫ z, Real.exp (-s*(z.1 : Real)) ∂mu) ≤ Real.exp (-s*d)) ∧
      (∀ s : Real, 0 ≤ s →
        (∫ z, Real.exp (-s*|z.2|) ∂mu) ≤ Real.exp (-s*b)) ∧
      (∀ v t : Real,
        (∫ z, Complex.exp (Complex.I * (↑(v*(z.1 : Real)+t*z.2) : Complex)) ∂mu) =
          Complex.exp (Complex.I * (↑(v*d+t*(if positive then b else -b)) : Complex) +
            ∫ z, Complex.exp (Complex.I *
              (↑(v*(z.1 : Real)+t*z.2) : Complex))-1 ∂J)) := by
  sorry
