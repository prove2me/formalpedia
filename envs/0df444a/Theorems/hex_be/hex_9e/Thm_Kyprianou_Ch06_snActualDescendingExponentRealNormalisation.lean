-- Prove2me | Theorems.hex_be.hex_9e.Thm_Kyprianou_Ch06_snActualDescendingExponentRealNormalisation
-- name    : Kyprianou.Ch06.snActualDescendingExponentRealNormalisation
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T18:15:52.559413+00:00
-- url     : https://prove2.me/theorems/be9eb18a-787d-5c52-87ab-6e05223de94e
-- title:
--   Positive real normalisation of the actual descending ladder-height exponent
-- statement:
--   For the actual descending ladder height law of a positive-mean spectrally negative Lévy process, the positive real Laplace exponent is proportional to the integrated negative tail expression with one strictly positive constant.
-- source:
--   Kyprianou (2006), Exercise 6.5; Wiener–Hopf factorisation and integrated negative Lévy tail.

import Definitions.hex_d8.hex_4e.Def_Kyprianou_Ch06_LevyKhintchineTriple
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Definitions.hex_cd.hex_69.Def_Kyprianou_Ch06_IndexedExcursion
import Definitions.hex_18.hex_26.Def_Kyprianou_Ch06_AdmissibleLocalTime
import Definitions.hex_98.hex_88.Def_Kyprianou_Ch06_RunningMaximumAndContact
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false

namespace Kyprianou.Ch06

theorem snActualDescendingExponentRealNormalisation
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (X : NNReal → Omega → Real)
    (F : NNReal → MeasurableSpace Omega)
    (Ldown : NNReal → Omega → NNReal)
    (b mu : Real) (sigma2 : NNReal) (nu : Measure Real)
    (hatKappa : Complex → Complex)
    (hX : IsRealLevyProcess P X)
    (hTriplet : IsLevyKhintchineTriplet P X b sigma2 nu)
    (hNoPositiveJumps : nu (Set.Ioi 0) = 0)
    (hMean : Integrable (X 1) P ∧
      (∫ omega, X 1 omega ∂P) = mu ∧ 0 < mu)
    (hDescLocal : IsAdmissibleLocalTimeAtMaximum P F
      (fun t omega => -X t omega) Ldown)
    (hDescLaw : ∀ (t : NNReal) (beta : Complex), 0 ≤ beta.re →
      (∫ omega,
        let tau := inverseLocalTime Ldown t omega
        if tau = ⊤ then (0 : Complex)
        else Complex.exp (-beta *
          (↑(runningMaximum (fun s w => -X s w)
            (tau.untopD 0) omega) : Complex)) ∂P) =
        Complex.exp (-(↑(t : Real) : Complex) * hatKappa beta))
    (hTail : ((∫⁻ x in Set.Iio (-1 : Real),
      nu (Set.Iio x) ∂volume) < ⊤)) :
    (∃ c : Real, 0 < c ∧
      (∀ q : Real, 0 < q →
        hatKappa (↑q : Complex) = (↑(c * (mu + q * (sigma2 : Real) / 2 +
          ∫ t in Set.Ioi (0 : Real), (1 - Real.exp (-q*t)) *
            (nu (Set.Iio (-t))).toReal)) : Complex))) := by
  sorry

end Kyprianou.Ch06
