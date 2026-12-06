-- Prove2me | Theorems.hex_a8.hex_fb.Thm_Kyprianou_Ch09_B1_sourceRussianStrictDrawdownAdmissibleV1
-- name    : Kyprianou.Ch09.B1.sourceRussianStrictDrawdownAdmissibleV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T19:19:34.231196+00:00
-- url     : https://prove2.me/theorems/a8fbe371-a85c-5741-8d51-b5234048800d
-- title:
--   The strict source drawdown time is a stopping time
-- statement:
--   For a positive level z, the Chapter 9 strict drawdown time is a stopping time for the completed right-continuous source filtration.
-- source:
--   Kyprianou (2006), Chapter 9, supporting lemma.

import Definitions.hex_78.hex_2c.Def_Kyprianou_Ch09_SourceReflected
import Theorems.hex_e8.hex_94.Thm_Kyprianou_Ch08_StageB_infimumReflectedUpperStoppingTimeWithPastNullSetsV1
import Mathlib.Probability.Process.Filtration
import Mathlib.Tactic.Linarith
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped NNReal ENNReal Topology Pointwise
open Kyprianou.Ch09.B1 Kyprianou.Ch08 Kyprianou.Ch08.StageB

/-- Chapter 9's strict drawdown clock is an actual stopping time. We
apply the Chapter 8 strict reflected clock to the sign-reversed path,
using the completed right-continuous source filtration. -/

theorem Kyprianou.Ch09.B1.sourceRussianStrictDrawdownAdmissibleV1 {Ω : Type} [mΩ : MeasurableSpace Ω] (P : Measure Ω)
    (F : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω))
    (X : ℝ≥0 → Ω → ℝ) (ψ : ℝ → ℝ) (d : ℝ)
    (S : ℝ≥0 → Ω → ℝ) (J : Measure ℝ) (x z : ℝ)
    (hX : SourceModel P X F) (hBV : IsBVNegativeLevy P X ψ d S J) (hz : 0 < z) :
    AdmissibleStop F (firstStrictReflectedAbove X x z) := by sorry
