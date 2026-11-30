-- Prove2me | Theorems.hex_7e.hex_3a.Thm_not_simpleFunctionHasNegInf_map_ennreal
-- name    : not_simpleFunctionHasNegInf_map_ennreal
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-12T23:51:35.721206+00:00
-- url     : https://prove2.me/theorems/7e3af1f7-7c36-4808-9eb1-c16e25615172
-- title:
--   Source theorem: not_simpleFunctionHasNegInf_map_ennreal
-- statement:
--   Source theorem extracted from ProbabilityTheory.chapter_06.def_6_2, with its proposition and original proof recorded separately.
-- source:
--   https://github.com/wkshum/ProbabilityTheory/blob/e6387d4fd8005d627d2aec40d10f039ddb4e4b40/ProbabilityTheory/chapter_06/def_6_2.lean

import Definitions.hex_e4.hex_c8.Def_ProbabilityTheory_chapter_06_def_6_2_F001
import Definitions.hex_03.hex_10.Def_ProbabilityTheory_chapter_06_def_6_2_F000
import Mathlib.MeasureTheory.Function.SimpleFunc
import Mathlib.Tactic
open MeasureTheory
open scoped BigOperators
variable {Ω : Type*} [MeasurableSpace Ω]

theorem not_simpleFunctionHasNegInf_map_ennreal
    (μ : Measure Ω) (X : SimpleFunc Ω ENNReal) :
    ¬ simpleFunctionHasNegInf μ (X.map fun x : ENNReal => (x : EReal)) := by
  sorry
