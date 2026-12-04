-- Prove2me | Theorems.hex_c9.hex_0e.Thm_frozenCappedPrefixMarksValidV9
-- name    : frozenCappedPrefixMarksValidV9
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-03T09:53:45.714055+00:00
-- url     : https://prove2.me/theorems/c90e6035-05eb-52f4-9e77-16f9c1d30b31
-- title:
--   Validity of the excursion marks of a capped frozen prefix
-- statement:
--   Freeze a càdlàg path at a deterministic time, retaining the old clock strictly before that time and then replacing it by a cap above the old values and a linear continuation. If the original clock is supported at the maximum, the frozen prefix marks are valid.
-- source:
--   Kyprianou Chapter 6, Theorem 6.15, marked regeneration

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Definitions.hex_18.hex_26.Def_Kyprianou_Ch06_AdmissibleLocalTime
import Definitions.hex_db.hex_b0.Def_Kyprianou_Ch02_AbstractPoissonRandomMeasureV8
import Definitions.hex_3f.hex_dc.Def_Kyprianou_Ch06_ContinuousLocalTimeAtMaximum
import Definitions.hex_eb.hex_c6.Def_stoppedPrefixPathX
import Definitions.hex_75.hex_e7.Def_stoppedPrefixPathL
import Mathlib.Analysis.SpecificLimits.Basic
import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Definitions.hex_18.hex_26.Def_Kyprianou_Ch06_AdmissibleLocalTime
import Definitions.hex_db.hex_b0.Def_Kyprianou_Ch02_AbstractPoissonRandomMeasureV8
import Definitions.hex_3f.hex_dc.Def_Kyprianou_Ch06_ContinuousLocalTimeAtMaximum
import Definitions.hex_eb.hex_c6.Def_stoppedPrefixPathX
import Definitions.hex_75.hex_e7.Def_stoppedPrefixPathL
import Theorems.hex_0a.hex_11.Thm_Kyprianou_Ch06_Bridges_pointwiseCanonicalConfigurationMeasurableV2
import Theorems.hex_79.hex_c3.Thm_AvramDividend_Classical_one_sided_limits_bddAbove_Icc
import Definitions.hex_eb.hex_c6.Def_stoppedPrefixPathX
import Definitions.hex_75.hex_e7.Def_stoppedPrefixPathL
import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
import Theorems.hex_4d.hex_d3.Thm_Kyprianou_Ch06_Bridges_shiftedStoppedCadlagV2
import Theorems.hex_ac.hex_85.Thm_Kyprianou_Ch06_Bridges_noContactStrictBelowBaselineV2
import Theorems.hex_80.hex_fa.Thm_Kyprianou_Ch06_Bridges_clockPlateauInteriorNoContactV2
import Theorems.hex_d5.hex_1f.Thm_Kyprianou_Ch06_Bridges_inverseClockPlateauLevelV2
open MeasureTheory Set Filter Kyprianou.Ch06
open scoped NNReal ENNReal
set_option autoImplicit false

theorem frozenCappedPrefixMarksValidV9 {Ω : Type} (X : NNReal → Ω → ℝ)
    (L : NNReal → Ω → NNReal) (w : Ω) (T c : NNReal)
    (hcap : ∀ u < T, L u w ≤ c)
    (hMon : Monotone (fun u => L u w)) (hSupp : HasLocalTimeSupportAtMaximum X L w)
    (hRt : ∀ u, ContinuousWithinAt (fun v => X v w) (Ici u) u)
    (hLt : ∀ u : NNReal, 0 < u → ∃ y : ℝ, Tendsto (fun v => X v w) (nhdsWithin u (Iio u)) (nhds y))
    (hBd : ∀ u, BddAbove ((fun v => X v w) '' Icc 0 u)) :
    ∀ s z, indexedExcursionDataV2 (stoppedPrefixPathX X T)
      (fun u w => if u < T then L u w else c + (u-T)) s w = some z →
      ValidExcursionMarkV2 z := by sorry
