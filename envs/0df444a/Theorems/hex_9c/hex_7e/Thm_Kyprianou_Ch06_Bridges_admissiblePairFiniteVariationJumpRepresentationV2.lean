-- Prove2me | Theorems.hex_9c.hex_7e.Thm_Kyprianou_Ch06_Bridges_admissiblePairFiniteVariationJumpRepresentationV2
-- name    : Kyprianou.Ch06.Bridges.admissiblePairFiniteVariationJumpRepresentationV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T18:35:48.056982+00:00
-- url     : https://prove2.me/theorems/9c7e4694-6566-58a0-9b95-7b5fea391e12
-- title:
--   Pure-jump finite-variation representations of admissible exponential-time factors
-- statement:
--   Construct the finite-variation Lévy representation for each signed cone from its convolution roots using bounded weighted root measures on a compactification. Spatial support at zero excludes spatial drifts; the product at spatial frequency zero fixes the sum of time coordinates to an exponential law, excluding both nonnegative time drifts.
-- source:
--   Kyprianou (2006), Corollary 6.19

import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Definitions.hex_55.hex_ae.Def_Kyprianou_Ch06_AdmissibleWienerHopfFactor
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Integral.Bochner.Set
open MeasureTheory Set Filter Kyprianou.Ch06
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem Kyprianou.Ch06.Bridges.admissiblePairFiniteVariationJumpRepresentationV2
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
          Complex.exp (∫ z, Complex.exp (Complex.I * (↑(v * (z.1 : Real) + t * z.2) : Complex)) - 1 ∂mm)) := by
  sorry
