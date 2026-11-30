-- Prove2me | Theorems.hex_b7.hex_ed.Thm_Kyprianou_Ch06_Bridges_noncompoundRegularStrictSideV2
-- name    : Kyprianou.Ch06.Bridges.noncompoundRegularStrictSideV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T13:28:54.707041+00:00
-- url     : https://prove2.me/theorems/b7ed33af-b039-5148-b338-8430bd620bdd
-- title:
--   Noncompound Lévy process has a regular strict side
-- statement:
--   If neither open side is regular, the proved Worker A theorem gives closed-positive regularity. Corollary 6.6 then contradicts noncompoundness.
-- source:
--   Kyprianou (2006), Theorem 6.16

import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Definitions.hex_32.hex_d4.Def_Kyprianou_Ch06_RegularityAtFirstEntrance
open MeasureTheory Set Kyprianou.Ch06
open scoped NNReal
set_option autoImplicit false

/-- A noncompound Lévy process is regular for at least one strict half-line. -/
theorem Kyprianou.Ch06.Bridges.noncompoundRegularStrictSideV2 {Omega : Type} [MeasurableSpace Omega] (P : Measure Omega)
    [IsProbabilityMeasure P] (X : NNReal → Omega → Real)
    (hX : IsRealLevyProcess P X) (hNonCompound : ¬ IsCompoundPoissonProcess P X) :
    IsRegularFor P X 0 (Ioi 0) ∨ IsRegularFor P X 0 (Iio 0) := by
  sorry
