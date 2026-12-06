-- Prove2me | Theorems.hex_51.hex_c0.Thm_Kyprianou_Ch09_Games_sourceModelRealLevyV1
-- name    : Kyprianou.Ch09.Games.sourceModelRealLevyV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T19:08:28.58188+00:00
-- url     : https://prove2.me/theorems/51c0a5a8-bd73-50cd-b6cc-7d6597d03161
-- title:
--   Chapter 9 source models satisfy the Chapter 6 real Lévy law interface
-- statement:
--   The completed-natural-filtration source model has the measurable marginals, right-continuous paths with left limits, and genuine independent stationary increments needed for the earlier fluctuation results.
-- source:
--   Kyprianou (2006), Chapter 9, supporting lemma.

import Definitions.hex_7a.hex_3f.Def_Kyprianou_Ch09_SourceCore
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set
open scoped NNReal BigOperators
open Kyprianou.Ch09.B1

/-- The Chapter 9 genuine source model supplies the complete real Lévy
law interface used by the established Chapters 6 and 7 fluctuation proofs. -/

theorem Kyprianou.Ch09.Games.sourceModelRealLevyV1 {Ω : Type} [MeasurableSpace Ω]
    (P : Measure Ω) (F : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω))
    (X : ℝ≥0 → Ω → ℝ) (hX : SourceModel P X F) :
    Kyprianou.Ch06.IsRealLevyProcess P X := by sorry
