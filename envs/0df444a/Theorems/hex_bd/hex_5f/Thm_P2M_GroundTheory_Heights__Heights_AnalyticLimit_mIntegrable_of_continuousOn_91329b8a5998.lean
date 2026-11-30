-- Prove2me | Theorems.hex_bd.hex_5f.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_mIntegrable_of_continuousOn_91329b8a5998
-- name    : P2M_GroundTheory_Heights__Heights_AnalyticLimit_mIntegrable_of_continuousOn_91329b8a5998
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T11:10:37.567135+00:00
-- url     : https://prove2.me/theorems/bd5f202b-b239-5a8b-8124-00121f6dbdc3
-- title:
--   P2 M Ground Theory Heights  Heights Analytic Limit m Integrable of continuous On 91329b8a5998: P2 M Ground Theory Heights  Heights Analytic Limit m Integrable of continuous On 91329b8a5998
-- statement:
--   The P2 M Ground Theory Heights  Heights Analytic Limit m Integrable of continuous On 91329b8a5998 construction uses the P2 M Ground Theory Heights  Heights Analytic Limit m Integrable of continuous On 91329b8a5998 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/AnalyticLimit/PPolynomialInWeights.lean#L44-L49
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/AnalyticLimit/PPolynomialInWeights.lean#L44-L49

import Mathlib
import Definitions.hex_d3.hex_c6.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_PotentialContDiffAt
import Definitions.hex_5a.hex_4b.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_ConvergenceStatements
import Definitions.hex_31.hex_c9.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_PPolynomialInWeights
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
open MeasureTheory
open ReciprocityTheory.AnForm (hessC maDens mdisc)
open ReciprocityTheory.AnForm.M (FinHolAtlas LocPot IsPotential mInt ChartPartition locDens integralWith
  MIntegrable)
noncomputable section
variable {D : ℕ} {X : Type} [TopologicalSpace X] {ι : Type} [Fintype ι]

theorem P2M_GroundTheory_Heights__Heights_AnalyticLimit_mIntegrable_of_continuousOn_91329b8a5998 (A : FinHolAtlas D X) (Φ : Fin D → LocPot X)
    (hΦ : ∀ k, IsPotential A (Φ k)) (w : X → ℝ)
    (hw : ∀ j, ContinuousOn (fun y => w ((A.chart j).symm y)) (A.chart j).target) :
    MIntegrable A Φ w := by sorry

alias «GroundTheory».«Heights₂».«Heights».«AnalyticLimit».«mIntegrable_of_continuousOn» := P2M_GroundTheory_Heights__Heights_AnalyticLimit_mIntegrable_of_continuousOn_91329b8a5998
