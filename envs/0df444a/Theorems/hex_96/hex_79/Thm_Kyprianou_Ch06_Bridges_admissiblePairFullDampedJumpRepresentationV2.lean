-- Prove2me | Theorems.hex_96.hex_79.Thm_Kyprianou_Ch06_Bridges_admissiblePairFullDampedJumpRepresentationV2
-- name    : Kyprianou.Ch06.Bridges.admissiblePairFullDampedJumpRepresentationV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T22:53:53.504804+00:00
-- url     : https://prove2.me/theorems/96790802-2bd4-420c-bb65-0988e7a26b85
-- title:
--   Pure-jump damped transforms of the admissible factor pair
-- statement:
--   The full damped cone representations have nonnegative drift. The exponential time sum has positive mass arbitrarily close to zero, and each admissible spatial factor has mass arbitrarily near zero; these facts eliminate both drift coordinates. The resulting pure-jump representations hold for the joint characteristic transform and both closed right half-planes.
-- source:
--   Kyprianou (2006), Theorem 6.16

import Mathlib
import Definitions.hex_55.hex_ae.Def_Kyprianou_Ch06_AdmissibleWienerHopfFactor
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
open MeasureTheory Set Filter Kyprianou.Ch06 ProbabilityTheory
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem Kyprianou.Ch06.Bridges.admissiblePairFullDampedJumpRepresentationV2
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
    ∃ mp mm : Measure (NNReal × Real),
      mp {(0,0)} = 0 ∧ mm {(0,0)} = 0 ∧
      mp {z | z.2 < 0} = 0 ∧ mm {z | 0 < z.2} = 0 ∧
      Integrable (fun z => min 1 ((z.1 : Real) + |z.2|)) mp ∧
      Integrable (fun z => min 1 ((z.1 : Real) + |z.2|)) mm ∧
      (∀ v t : Real, Integrable (fun z => Complex.exp (Complex.I * (↑(v * (z.1 : Real) + t * z.2) : Complex)) - 1) mp) ∧
      (∀ v t : Real, Integrable (fun z => Complex.exp (Complex.I * (↑(v * (z.1 : Real) + t * z.2) : Complex)) - 1) mm) ∧
      (∀ v t : Real,
        (∫ z, Complex.exp (Complex.I * (↑(v * (z.1 : Real) + t * z.2) : Complex)) ∂muPlus) =
          Complex.exp (∫ z, Complex.exp (Complex.I * (↑(v * (z.1 : Real) + t * z.2) : Complex)) - 1 ∂mp)) ∧
      (∀ v t : Real,
        (∫ z, Complex.exp (Complex.I * (↑(v * (z.1 : Real) + t * z.2) : Complex)) ∂muMinus) =
          Complex.exp (∫ z, Complex.exp (Complex.I * (↑(v * (z.1 : Real) + t * z.2) : Complex)) - 1 ∂mm)) ∧
      (∀ a c : Complex, 0 ≤ a.re → 0 ≤ c.re →
        Integrable (fun z => Complex.exp (-a*(↑(z.1 : Real) : Complex)-c*(↑(|z.2| : Real) : Complex))-1) mp ∧
        (∫ z, Complex.exp (-a*(↑(z.1 : Real) : Complex)-c*(↑(|z.2| : Real) : Complex)) ∂muPlus) =
          Complex.exp (∫ z, Complex.exp (-a*(↑(z.1 : Real) : Complex)-c*(↑(|z.2| : Real) : Complex))-1 ∂mp)) ∧
      (∀ a c : Complex, 0 ≤ a.re → 0 ≤ c.re →
        Integrable (fun z => Complex.exp (-a*(↑(z.1 : Real) : Complex)-c*(↑(|z.2| : Real) : Complex))-1) mm ∧
        (∫ z, Complex.exp (-a*(↑(z.1 : Real) : Complex)-c*(↑(|z.2| : Real) : Complex)) ∂muMinus) =
          Complex.exp (∫ z, Complex.exp (-a*(↑(z.1 : Real) : Complex)-c*(↑(|z.2| : Real) : Complex))-1 ∂mm)) := by
  sorry
