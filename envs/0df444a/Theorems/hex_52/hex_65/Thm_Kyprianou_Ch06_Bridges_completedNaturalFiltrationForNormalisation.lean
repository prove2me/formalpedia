-- Prove2me | Theorems.hex_52.hex_65.Thm_Kyprianou_Ch06_Bridges_completedNaturalFiltrationForNormalisation
-- name    : Kyprianou.Ch06.Bridges.completedNaturalFiltrationForNormalisation
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T11:46:23.528886+00:00
-- url     : https://prove2.me/theorems/52656d1e-ab7a-54a7-adcd-95c834754d0a
-- title:
--   completedNaturalFiltrationForNormalisation
-- statement:
--   Construct the completed natural filtration for the normalised Chapter 6 process on a complete probability space and obtain right continuity and the Chapter 6 filtration conditions.
-- source:
--   Kyprianou (2006), Chapter 6, cross-chapter interface

import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Definitions.hex_44.hex_14.Def_Kyprianou_Ch03_CompletedNaturalFiltration
import Definitions.hex_3f.hex_dc.Def_Kyprianou_Ch06_ContinuousLocalTimeAtMaximum
open MeasureTheory Filter Set ProbabilityTheory
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem Kyprianou.Ch06.Bridges.completedNaturalFiltrationForNormalisation
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] [P.IsComplete]
    (X : NNReal → Ω → ℝ) (h : Kyprianou.Ch06.IsRealLevyProcess P X) :
    let Y : NNReal → Ω → ℝ := fun t w => if t = 0 then 0 else X t w
    ∃ F : Filtration NNReal (inferInstance : MeasurableSpace Ω),
      Kyprianou.Ch03.IsCompletedNaturalFiltration P Y F ∧
      F.IsRightContinuous ∧ Kyprianou.Ch06.IsFiltration (fun t => F t) := by
  sorry
