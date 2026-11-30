-- Prove2me | Theorems.hex_9f.hex_6c.Thm_Kyprianou_Ch06_snActualDescendingExponentNormalisation
-- name    : Kyprianou.Ch06.snActualDescendingExponentNormalisation
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T11:39:07.724621+00:00
-- url     : https://prove2.me/theorems/9f6c0a52-9c14-5567-8ee6-757fb6b95000
-- title:
--   Normalised actual descending ladder-height exponent for positive-mean spectrally negative Lévy processes
-- statement:
--   For the actual descending ladder height law, the same positive local-time normalisation constant gives both the imaginary-axis and nonnegative real-axis integrated-tail expressions for its exponent.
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

theorem snActualDescendingExponentNormalisation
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
      (∀ theta : Real,
        hatKappa (Complex.I * (↑theta : Complex)) =
          (↑c : Complex) *
            ((↑mu : Complex) +
              Complex.I * (↑(theta * (sigma2 : Real) / 2) : Complex) +
              ∫ x in Set.Iio (0 : Real),
                (1 - Complex.exp (Complex.I *
                   (↑(theta * x) : Complex))) *
                (↑((nu (Set.Iio x)).toReal) : Complex) ∂volume)) ∧
      (∀ q : Real, 0 ≤ q →
        hatKappa (↑q : Complex) = (↑(c * (mu + q * (sigma2 : Real) / 2 +
          ∫ t in Set.Ioi (0 : Real), (1 - Real.exp (-q*t)) *
            (nu (Set.Iio (-t))).toReal)) : Complex))) := by
  sorry

end Kyprianou.Ch06
