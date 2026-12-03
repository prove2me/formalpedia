-- Prove2me | Theorems.hex_8a.hex_3e.Thm_Kyprianou_Ch06_Bridges_shiftedCanonicalTailTerminalV4
-- name    : Kyprianou.Ch06.Bridges.shiftedCanonicalTailTerminalV4
-- status  : Open
-- author  : @WillR
-- created : 2026-12-02T19:30:09.673209+00:00
-- url     : https://prove2.me/theorems/8a3ed1f8-3896-5e3a-b034-0b53df7443a4
-- title:
--   Kyprianou.Ch06.Bridges.shiftedCanonicalTailTerminalV4
-- statement:
--   Automatically extracted helper theorem Kyprianou.Ch06.Bridges.shiftedCanonicalTailTerminalV4 from oversized parent candidate af7a7d17d31f7e4221b46d54326ef15a7a2c76e8dd1d6f6fbe868a8c1b7ed495.
-- source:
--   candidate-decomposition:f54a6bb6-64b6-56e6-b2cf-0f26dbb553b7:af7a7d17d31f7e4221b46d54326ef15a7a2c76e8dd1d6f6fbe868a8c1b7ed495

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Definitions.hex_18.hex_26.Def_Kyprianou_Ch06_AdmissibleLocalTime
import Definitions.hex_db.hex_b0.Def_Kyprianou_Ch02_AbstractPoissonRandomMeasureV8
import Mathlib.Analysis.SpecificLimits.Basic
import Definitions.hex_45.hex_d0.Def_Kyprianou_Ch06_Bridges_canonicalStateFromTripleV3
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false
open Kyprianou.Ch06 Set

namespace Kyprianou.Ch06.Bridges
theorem shiftedCanonicalTailTerminalV4
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (X : NNReal → Omega → Real) (F : NNReal → MeasurableSpace Omega)
    (L : NNReal → Omega → NNReal)
    (hX : IsRealLevyProcess P X)
    (hLocal : IsAdmissibleLocalTimeAtMaximum P F X L)
    (hRegular : ∀ᵐ w ∂P,
      Continuous (fun t : NNReal => L t w) ∧ L 0 w = 0)
    (hMesh : ∀ s : NNReal, ∀ᵐ w ∂P,
      Tendsto (fun n : Nat => excursionInverseClockV2 L
        (s + 1 / ((n : NNReal) + 1)) w) atTop
        (nhds (excursionInverseClockV2 L s w)))
    (s : NNReal) :
    ∀ᵐ w ∂P, excursionInverseClockV2 L s w ≠ ⊤ →
      (canonicalStateFromTripleV3
        (ShiftedLocalTimeTriple X L (excursionInverseClockV2 L s) w)).2.1 =
      terminalExcursionV2 X L w := by sorry
end Kyprianou.Ch06.Bridges
