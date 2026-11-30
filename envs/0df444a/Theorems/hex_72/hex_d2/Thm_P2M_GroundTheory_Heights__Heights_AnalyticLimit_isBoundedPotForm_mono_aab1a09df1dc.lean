-- Prove2me | Theorems.hex_72.hex_d2.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_isBoundedPotForm_mono_aab1a09df1dc
-- name    : P2M_GroundTheory_Heights__Heights_AnalyticLimit_isBoundedPotForm_mono_aab1a09df1dc
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T08:42:15.925836+00:00
-- url     : https://prove2.me/theorems/72d2738f-2d7f-5ebc-af1f-fb3bb2c23c36
-- title:
--   P2 M Ground Theory Heights  Heights Analytic Limit is Bounded Pot Form mono aab1a09df1dc: P2 M Ground Theory Heights  Heights Analytic Limit is Bounded Pot Form mono aab1a09df1dc
-- statement:
--   The P2 M Ground Theory Heights  Heights Analytic Limit is Bounded Pot Form mono aab1a09df1dc construction uses the P2 M Ground Theory Heights  Heights Analytic Limit is Bounded Pot Form mono aab1a09df1dc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/AnalyticLimit/TailBound.lean#L47-L58
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/AnalyticLimit/TailBound.lean#L47-L58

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

theorem P2M_GroundTheory_Heights__Heights_AnalyticLimit_isBoundedPotForm_mono_aab1a09df1dc {A : FinHolAtlas D X} {Yo : Set X} {r : X → ℝ}
    (hr : ∀ x ∈ Yo, Real.exp 1 ≤ r x) {Om : KaehlerForm A} {C₁ C₁' : ℝ} (hC : C₁ ≤ C₁')
    {th : LocPot X} {u : X → ℝ} (hT : IsBoundedPotForm A Yo r Om C₁ th u) :
    IsBoundedPotForm A Yo r Om C₁' th u := by sorry

alias «GroundTheory».«Heights₂».«Heights».«AnalyticLimit».«isBoundedPotForm_mono» := P2M_GroundTheory_Heights__Heights_AnalyticLimit_isBoundedPotForm_mono_aab1a09df1dc
