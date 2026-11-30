-- Prove2me | Theorems.hex_bb.hex_19.Thm_Kyprianou_Ch06_snSourcePositiveMeanBoundedSupremumNeg
-- name    : Kyprianou.Ch06.snSourcePositiveMeanBoundedSupremumNeg
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T18:57:47.767627+00:00
-- url     : https://prove2.me/theorems/bb19ede3-b99a-55d5-a883-a4e9bdb99026
-- title:
--   Positive-mean spectrally negative source has bounded negative supremum
-- statement:
--   A spectrally negative real Lévy process with integrable positive mean at time one has an almost surely bounded running supremum after negation.
-- source:
--   Kyprianou (2006), Chapters 4 and 6, positive-mean classification.

import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Definitions.hex_d8.hex_4e.Def_Kyprianou_Ch06_LevyKhintchineTriple
open MeasureTheory Filter Set Kyprianou.Ch06
open scoped NNReal ENNReal Topology
set_option autoImplicit false

namespace Kyprianou.Ch06
theorem snSourcePositiveMeanBoundedSupremumNeg {Omega : Type} [mOmega : MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (X : NNReal → Omega → ℝ)
    (b mu : ℝ) (sigma2 : NNReal) (nu : Measure ℝ)
    (hX : IsRealLevyProcess P X)
    (hTriplet : IsLevyKhintchineTriplet P X b sigma2 nu)
    (hNoPositiveJumps : nu (Ioi 0) = 0)
    (hMean : Integrable (X 1) P ∧ (∫ w, X 1 w ∂P) = mu ∧ 0 < mu) :
    ∀ᵐ w ∂P, BddAbove (range (fun t : NNReal => -X t w)) := by
  sorry
end Kyprianou.Ch06
