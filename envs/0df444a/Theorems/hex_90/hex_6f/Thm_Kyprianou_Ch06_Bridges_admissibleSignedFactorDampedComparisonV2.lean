-- Prove2me | Theorems.hex_90.hex_6f.Thm_Kyprianou_Ch06_Bridges_admissibleSignedFactorDampedComparisonV2
-- name    : Kyprianou.Ch06.Bridges.admissibleSignedFactorDampedComparisonV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T23:00:19.052013+00:00
-- url     : https://prove2.me/theorems/906f1808-fb30-42df-bf92-6c36cd07dcd6
-- title:
--   Compare complex damped transforms of the actual signed factors
-- statement:
--   The ratio of two damped transforms of each admissible factor equals the exponential of the difference of the signed Lévy kernel integrals, in multiplicative form without division. Uniqueness of the joint jump exponent identifies both signed jump measures as the respective restrictions of the exponential-time Lévy kernel.
-- source:
--   Kyprianou (2006), Theorem 6.16

import Theorems.hex_96.hex_79.Thm_Kyprianou_Ch06_Bridges_admissiblePairFullDampedJumpRepresentationV2
import Theorems.hex_44.hex_38.Thm_Kyprianou_Ch06_Bridges_exponentialTimeLevyKernelGenericMeasureV2
import Theorems.hex_e3.hex_cc.Thm_Kyprianou_Ch06_Bridges_finiteVariationJointJumpExponentInjectiveV2
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Definitions.hex_55.hex_ae.Def_Kyprianou_Ch06_AdmissibleWienerHopfFactor
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false

open Kyprianou.Ch06 Set

theorem Kyprianou.Ch06.Bridges.admissibleSignedFactorDampedComparisonV2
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
