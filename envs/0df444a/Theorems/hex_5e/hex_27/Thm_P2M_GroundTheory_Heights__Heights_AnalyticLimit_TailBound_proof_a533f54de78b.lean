-- Prove2me | Theorems.hex_5e.hex_27.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_TailBound_proof_a533f54de78b
-- name    : P2M_GroundTheory_Heights__Heights_AnalyticLimit_TailBound_proof_a533f54de78b
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T08:41:20.37973+00:00
-- url     : https://prove2.me/theorems/5e278e2e-17b0-4d4c-9af3-7f76935a2375
-- title:
--   P2 M Ground Theory Heights  Heights Analytic Limit Tail Bound proof a533f54de78b: P2 M Ground Theory Heights  Heights Analytic Limit Tail Bound proof a533f54de78b
-- statement:
--   The P2 M Ground Theory Heights  Heights Analytic Limit Tail Bound proof a533f54de78b construction uses the P2 M Ground Theory Heights  Heights Analytic Limit Tail Bound proof a533f54de78b property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/AnalyticLimit/TailBound.lean#L60-L97
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/AnalyticLimit/TailBound.lean#L60-L97

import Mathlib
import Definitions.hex_bc.hex_79.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_StListTailLog
import Definitions.hex_ef.hex_6f.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_StBoundingKaehler
import Definitions.hex_d4.hex_b3.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_TailDimZero
import Definitions.hex_0f.hex_be.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_LinearWeights
import Definitions.hex_91.hex_d8.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_TailBound
import Theorems.hex_92.hex_76.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_LinearWeights_proof_f4b36411ee7f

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

theorem P2M_GroundTheory_Heights__Heights_AnalyticLimit_TailBound_proof_a533f54de78b (h₁ : ListTailLog.Statement) (h₂ : BoundingKaehler.Statement) :
    TailBound.Statement := by sorry

alias «GroundTheory».«Heights₂».«Heights».«AnalyticLimit».«TailBound».«proof» := P2M_GroundTheory_Heights__Heights_AnalyticLimit_TailBound_proof_a533f54de78b
