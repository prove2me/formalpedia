-- Prove2me | Theorems.hex_95.hex_61.Thm_Kyprianou_Ch06_admissibleFactorSignedFrullaniV2
-- name    : Kyprianou.Ch06.admissibleFactorSignedFrullaniV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T10:39:31.885154+00:00
-- url     : https://prove2.me/theorems/95614504-839f-52ad-878b-e88faad2883f
-- title:
--   Signed Frullani representation of admissible Wiener–Hopf factors
-- statement:
--   Any admissible pair with the exponential-time Lévy characteristic product has its positive and negative joint characteristic functions given by the corresponding strict-sign parts of the joint exponential-time Lévy measure. This identifies the full time-position laws independently of any particular factor construction.
-- source:
--   Kyprianou (2006), Lemma 6.17 and Corollary 6.19

import Mathlib
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Definitions.hex_55.hex_ae.Def_Kyprianou_Ch06_AdmissibleWienerHopfFactor
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false

namespace Kyprianou.Ch06

/-- Explicit signed Frullani transforms for any admissible factor pair. -/
theorem admissibleFactorSignedFrullaniV2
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
    (∀ vartheta theta : Real,
      (∫ z : NNReal × Real,
        Complex.exp (Complex.I *
          (↑(vartheta * (z.1 : Real) + theta * z.2) : Complex)) ∂muPlus) =
        Complex.exp (∫ t in Set.Ioi (0 : Real),
          ∫ omega,
            if 0 < X t.toNNReal omega then
              (Complex.exp (Complex.I *
                (↑(vartheta * t + theta * X t.toNNReal omega) : Complex)) - 1) *
                  Complex.exp (↑(-p * t) : Complex) / (↑t : Complex)
            else (0 : Complex) ∂P ∂volume)) ∧
    (∀ vartheta theta : Real,
      (∫ z : NNReal × Real,
        Complex.exp (Complex.I *
          (↑(vartheta * (z.1 : Real) + theta * z.2) : Complex)) ∂muMinus) =
        Complex.exp (∫ t in Set.Ioi (0 : Real),
          ∫ omega,
            if X t.toNNReal omega < 0 then
              (Complex.exp (Complex.I *
                (↑(vartheta * t + theta * X t.toNNReal omega) : Complex)) - 1) *
                  Complex.exp (↑(-p * t) : Complex) / (↑t : Complex)
            else (0 : Complex) ∂P ∂volume)) := by
  sorry

end Kyprianou.Ch06
