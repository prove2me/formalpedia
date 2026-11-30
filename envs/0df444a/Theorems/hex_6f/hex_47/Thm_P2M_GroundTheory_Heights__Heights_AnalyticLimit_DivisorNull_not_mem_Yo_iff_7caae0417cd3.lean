-- Prove2me | Theorems.hex_6f.hex_47.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_DivisorNull_not_mem_Yo_iff_7caae0417cd3
-- name    : P2M_GroundTheory_Heights__Heights_AnalyticLimit_DivisorNull_not_mem_Yo_iff_7caae0417cd3
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T09:02:57.980794+00:00
-- url     : https://prove2.me/theorems/6f47128b-1f9f-4889-a810-96e943b7fabb
-- title:
--   P2 M Ground Theory Heights  Heights Analytic Limit Divisor Null not mem Yo iff 7caae0417cd3: P2 M Ground Theory Heights  Heights Analytic Limit Divisor Null not mem Yo iff 7caae0417cd3
-- statement:
--   The P2 M Ground Theory Heights  Heights Analytic Limit Divisor Null not mem Yo iff 7caae0417cd3 construction uses the P2 M Ground Theory Heights  Heights Analytic Limit Divisor Null not mem Yo iff 7caae0417cd3 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/AnalyticLimit/PDivisorNull.lean#L19-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/AnalyticLimit/PDivisorNull.lean#L19-L25

import Mathlib
import Definitions.hex_e8.hex_f2.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_StDivisorNull
import Definitions.hex_cf.hex_a4.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_PDivisorNull
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.AnalyticLimit
open Metric
open ReciprocityTheory.AnForm.A (coordDiv)
open ReciprocityTheory.AnForm.M (FinHolAtlas IsCompatChart)
open GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Regular (RegChartData)
variable {D : ℕ} {X : Type} [TopologicalSpace X]

theorem P2M_GroundTheory_Heights__Heights_AnalyticLimit_DivisorNull_not_mem_Yo_iff_7caae0417cd3 {A : FinHolAtlas D X} (R : RegChartData A) (j : Fin R.n) {y : X}
    (hy : y ∈ (R.ψ j).source) (hW : R.ψ j y ∈ R.W j) :
    y ∉ R.Yo ↔ ∏ i ∈ R.S j, R.ψ j y i = 0 := by sorry

alias «GroundTheory».«Heights₂».«Heights».«AnalyticLimit».«DivisorNull».«not_mem_Yo_iff» := P2M_GroundTheory_Heights__Heights_AnalyticLimit_DivisorNull_not_mem_Yo_iff_7caae0417cd3
