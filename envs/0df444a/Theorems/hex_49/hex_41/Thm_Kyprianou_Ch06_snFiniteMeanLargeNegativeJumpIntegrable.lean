-- Prove2me | Theorems.hex_49.hex_41.Thm_Kyprianou_Ch06_snFiniteMeanLargeNegativeJumpIntegrable
-- name    : Kyprianou.Ch06.snFiniteMeanLargeNegativeJumpIntegrable
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T16:01:07.102302+00:00
-- url     : https://prove2.me/theorems/4941d2a7-51ec-468a-9e49-b5a3aaa7fc79
-- title:
--   Finite-mean spectrally negative process has integrable large negative jumps
-- statement:
--   A finite positive unit-marginal mean entails integrability of the large negative jump first moment.
-- source:
--   Kyprianou (2006), Exercise 6.5; Chapter 3 moment criterion.

import Mathlib.MeasureTheory.Integral.Lebesgue.Map
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Definitions.hex_d8.hex_4e.Def_Kyprianou_Ch06_LevyKhintchineTriple
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Definitions.hex_cd.hex_69.Def_Kyprianou_Ch06_IndexedExcursion
import Definitions.hex_18.hex_26.Def_Kyprianou_Ch06_AdmissibleLocalTime
import Definitions.hex_98.hex_88.Def_Kyprianou_Ch06_RunningMaximumAndContact
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false

open Kyprianou.Ch06 ProbabilityTheory Set

namespace Kyprianou.Ch06
theorem snFiniteMeanLargeNegativeJumpIntegrable
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (X : NNReal → Omega → Real)
    (b mu : Real) (sigma2 : NNReal) (nu : Measure Real)
    (hX : IsRealLevyProcess P X)
    (hTriplet : IsLevyKhintchineTriplet P X b sigma2 nu)
    (hNoPositiveJumps : nu (Set.Ioi 0) = 0)
    (hMean : Integrable (X 1) P ∧
      (∫ omega, X 1 omega ∂P) = mu ∧ 0 < mu) :
    IntegrableOn (fun y : ℝ => y) (Iic (-1 : ℝ)) nu := by
  sorry
end Kyprianou.Ch06
