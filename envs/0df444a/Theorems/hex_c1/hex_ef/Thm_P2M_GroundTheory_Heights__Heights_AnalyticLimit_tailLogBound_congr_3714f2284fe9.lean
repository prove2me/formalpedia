-- Prove2me | Theorems.hex_c1.hex_ef.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_tailLogBound_congr_3714f2284fe9
-- name    : P2M_GroundTheory_Heights__Heights_AnalyticLimit_tailLogBound_congr_3714f2284fe9
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T08:42:24.48507+00:00
-- url     : https://prove2.me/theorems/c1ef13dd-03d4-4a96-9106-fb51e8f5bae5
-- title:
--   P2 M Ground Theory Heights  Heights Analytic Limit tail Log Bound congr 3714f2284fe9: P2 M Ground Theory Heights  Heights Analytic Limit tail Log Bound congr 3714f2284fe9
-- statement:
--   The P2 M Ground Theory Heights  Heights Analytic Limit tail Log Bound congr 3714f2284fe9 construction uses the P2 M Ground Theory Heights  Heights Analytic Limit tail Log Bound congr 3714f2284fe9 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/AnalyticLimit/TailBound.lean#L28-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/AnalyticLimit/TailBound.lean#L28-L40

import Mathlib
import Definitions.hex_bc.hex_79.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_StListTailLog
import Definitions.hex_ef.hex_6f.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_StBoundingKaehler
import Definitions.hex_d4.hex_b3.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_TailDimZero
import Definitions.hex_0f.hex_be.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_LinearWeights
import Definitions.hex_91.hex_d8.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_TailBound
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
open ReciprocityTheory.AnForm.M (FinHolAtlas LocPot IsPotential)
open GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Regular (RegChartData ell errE)
variable {D : ℕ} {X : Type} [TopologicalSpace X]

theorem P2M_GroundTheory_Heights__Heights_AnalyticLimit_tailLogBound_congr_3714f2284fe9 {A : FinHolAtlas D X} {Yo : Set X} {r r' : X → ℝ}
    (h : ∀ x ∈ Yo, r x = r' x) {T : Fin D → LocPot X} {CE : ℝ}
    (hT : TailLogBound A Yo r T CE) : TailLogBound A Yo r' T CE := by sorry

alias «GroundTheory».«Heights₂».«Heights».«AnalyticLimit».«tailLogBound_congr» := P2M_GroundTheory_Heights__Heights_AnalyticLimit_tailLogBound_congr_3714f2284fe9
