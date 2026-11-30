-- Prove2me | Theorems.hex_8d.hex_09.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_System_curr_isSmoothPotForm_b5e63a2e7427
-- name    : P2M_GroundTheory_Heights__Heights_AnalyticLimit_System_curr_isSmoothPotForm_b5e63a2e7427
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T13:49:32.985561+00:00
-- url     : https://prove2.me/theorems/8d09d57f-f5eb-5bac-843e-4f7ab2de09dd
-- title:
--   P2 M Ground Theory Heights  Heights Analytic Limit System curr is Smooth Pot Form b5e63a2e7427: P2 M Ground Theory Heights  Heights Analytic Limit System curr is Smooth Pot Form b5e63a2e7427
-- statement:
--   The P2 M Ground Theory Heights  Heights Analytic Limit System curr is Smooth Pot Form b5e63a2e7427 construction uses the P2 M Ground Theory Heights  Heights Analytic Limit System curr is Smooth Pot Form b5e63a2e7427 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/AnalyticLimit/LinearWeights.lean#L60-L110
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/AnalyticLimit/LinearWeights.lean#L60-L110

import Mathlib
import Definitions.hex_30.hex_f8.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_PshShiftA
import Definitions.hex_c5.hex_9a.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_Objects
import Definitions.hex_86.hex_7a.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_KaehlerBound
import Definitions.hex_0f.hex_be.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_LinearWeights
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
open ReciprocityTheory.AnForm (levi)
open ReciprocityTheory.AnForm.M (FinHolAtlas LocPot IsPotential)
open GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Regular (RegChartData ell errE)
noncomputable section
variable {D : ℕ} {X : Type} [TopologicalSpace X]

theorem P2M_GroundTheory_Heights__Heights_AnalyticLimit_System_curr_isSmoothPotForm_b5e63a2e7427 {A : FinHolAtlas D X} {R : RegChartData A} (S : System R)
    (hr : ∀ x ∈ R.Yo, Real.exp 1 ≤ R.r x) (Om : KaehlerForm A)
    (h1 : LeviLe A Set.univ 1 (thetaOmega R) 1 Om.pot)
    (h2 : LeviLe A Set.univ (-1) Om.pot 1 (thetaOmega R)) (t : ℝ) (ht : 0 < t)
    (hl : S.ell₀ ≤ ell t) (he : errE S.C t ≤ 1) :
    IsSmoothPotForm A R.Yo R.r Om (|R.C| + |S.C|) (thetaOmega R) (S.uT t) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«AnalyticLimit».«System».«curr_isSmoothPotForm» := P2M_GroundTheory_Heights__Heights_AnalyticLimit_System_curr_isSmoothPotForm_b5e63a2e7427
