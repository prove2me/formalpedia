-- Prove2me | Theorems.hex_5c.hex_55.Thm_Kyprianou_Ch06_Bridges_admissibleFactorDampedComparisonV2
-- name    : Kyprianou.Ch06.Bridges.admissibleFactorDampedComparisonV2
-- status  : Open
-- author  : @WillR
-- created : 2026-11-29T22:58:18.060862+00:00
-- url     : https://prove2.me/theorems/5c55b905-bb52-520e-9ffa-9c33cb5c3624
-- title:
--   Comparison of damped signed admissible factor transforms
-- statement:
--   The two pure-jump damped representations identify their jump measures as the strictly signed restrictions of the common exponential-time Lévy kernel by characteristic-exponent injectivity. Comparing two nonnegative-real-part Laplace arguments, the difference of their integrable compensated kernels is transported through that measure. Exponentiating gives the stated transform comparison for both signs.
-- source:
--   Kyprianou (2006), Theorem 6.16

import Mathlib
import Definitions.hex_55.hex_ae.Def_Kyprianou_Ch06_AdmissibleWienerHopfFactor
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
open MeasureTheory Filter Set Kyprianou.Ch06
open scoped NNReal ENNReal
set_option autoImplicit false

theorem Kyprianou.Ch06.Bridges.admissibleFactorDampedComparisonV2
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (X : NNReal → Omega → Real) (p : Real)
    (psi : Real → Complex)
    (muPlus muMinus : Measure (NNReal × Real))
    (hp : 0 < p)
    (hX : IsRealLevyProcess P X)
    (hNonCompound : ¬ IsCompoundPoissonProcess P X)
    (hPsi : ∀ (t : NNReal) (theta : Real),
      (∫ omega,
        Complex.exp (Complex.I *
          (↑(theta * X t omega) : Complex)) ∂P) =
        Complex.exp (-(↑(t : Real) : Complex) * psi theta))
    (hPositive : IsAdmissibleWienerHopfFactor true muPlus)
    (hNegative : IsAdmissibleWienerHopfFactor false muMinus)
    (hFirst : ∀ (vartheta theta : Real),
      (∫ z : NNReal × Real,
        Complex.exp (Complex.I *
          (↑(vartheta * (z.1 : Real) + theta * z.2) : Complex)) ∂muPlus) *
      (∫ z : NNReal × Real,
        Complex.exp (Complex.I *
          (↑(vartheta * (z.1 : Real) + theta * z.2) : Complex)) ∂muMinus) =
        (↑p : Complex) /
          ((↑p : Complex) -
            Complex.I * (↑vartheta : Complex) + psi theta)) :
    (∀ (a c A C : Complex), 0 ≤ a.re → 0 ≤ c.re → 0 ≤ A.re → 0 ≤ C.re →
      (∫ z, Complex.exp (-a*(↑(z.1 : Real) : Complex)-c*(↑(|z.2| : Real) : Complex)) ∂muPlus) *
        Complex.exp (∫ r in Ioi (0 : Real), ∫ w,
          if 0 < X r.toNNReal w then
            (Complex.exp (-A*(r : Complex)-C*(↑(|X r.toNNReal w|) : Complex)) -
             Complex.exp (-a*(r : Complex)-c*(↑(|X r.toNNReal w|) : Complex))) *
              Complex.exp (↑(-p*r) : Complex)/(r : Complex)
          else 0 ∂P ∂volume) =
      ∫ z, Complex.exp (-A*(↑(z.1 : Real) : Complex)-C*(↑(|z.2| : Real) : Complex)) ∂muPlus) ∧
    (∀ (a c A C : Complex), 0 ≤ a.re → 0 ≤ c.re → 0 ≤ A.re → 0 ≤ C.re →
      (∫ z, Complex.exp (-a*(↑(z.1 : Real) : Complex)-c*(↑(|z.2| : Real) : Complex)) ∂muMinus) *
        Complex.exp (∫ r in Ioi (0 : Real), ∫ w,
          if X r.toNNReal w < 0 then
            (Complex.exp (-A*(r : Complex)-C*(↑(|X r.toNNReal w|) : Complex)) -
             Complex.exp (-a*(r : Complex)-c*(↑(|X r.toNNReal w|) : Complex))) *
              Complex.exp (↑(-p*r) : Complex)/(r : Complex)
          else 0 ∂P ∂volume) =
      ∫ z, Complex.exp (-A*(↑(z.1 : Real) : Complex)-C*(↑(|z.2| : Real) : Complex)) ∂muMinus) := by
  sorry
