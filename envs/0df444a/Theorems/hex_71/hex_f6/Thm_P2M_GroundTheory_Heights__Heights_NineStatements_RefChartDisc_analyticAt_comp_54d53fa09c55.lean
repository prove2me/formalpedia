-- Prove2me | Theorems.hex_71.hex_f6.Thm_P2M_GroundTheory_Heights__Heights_NineStatements_RefChartDisc_analyticAt_comp_54d53fa09c55
-- name    : P2M_GroundTheory_Heights__Heights_NineStatements_RefChartDisc_analyticAt_comp_54d53fa09c55
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T15:36:59.730457+00:00
-- url     : https://prove2.me/theorems/71f617ba-07c0-5ecf-a7c1-c029fa2843b1
-- title:
--   P2 M Ground Theory Heights  Heights Nine Statements Ref Chart Disc analytic At comp 54d53fa09c55: P2 M Ground Theory Heights  Heights Nine Statements Ref Chart Disc analytic At comp 54d53fa09c55
-- statement:
--   The P2 M Ground Theory Heights  Heights Nine Statements Ref Chart Disc analytic At comp 54d53fa09c55 construction uses the P2 M Ground Theory Heights  Heights Nine Statements Ref Chart Disc analytic At comp 54d53fa09c55 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ElementarySymmetric/PRefChartDisc.lean#L25-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ElementarySymmetric/PRefChartDisc.lean#L25-L35

import Mathlib
import Definitions.hex_5f.hex_5a.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_StRefChartDisc
import Definitions.hex_5f.hex_80.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_ContDiffMulOfTsupport
import Definitions.hex_b0.hex_41.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_PRefChartDisc
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.NineStatements
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo GroundTheory.Heights₂.Heights.LowerBoundFree Filter Topology
open ReciprocityTheory.AnForm.M (IsCompatChart FinHolAtlas)

theorem P2M_GroundTheory_Heights__Heights_NineStatements_RefChartDisc_analyticAt_comp_54d53fa09c55 {n : ℕ} {X : Type} [TopologicalSpace X] {A : FinHolAtlas n X}
    {e : OpenPartialHomeomorph X (Fin n → ℂ)} (he : IsCompatChart A e) {y : ℂ → X}
    (hy : AnalyticAt ℂ (fun s => e (y s)) 0) (hys : ∀ᶠ s in 𝓝 (0 : ℂ), y s ∈ e.source)
    {V : Set X} {F : X → ℂ} (hF : A.HoloOn V F) (h0 : y 0 ∈ V) :
    AnalyticAt ℂ (fun s => F (y s)) 0 := by sorry

alias «GroundTheory».«Heights₂».«Heights».«NineStatements».«RefChartDisc».«analyticAt_comp» := P2M_GroundTheory_Heights__Heights_NineStatements_RefChartDisc_analyticAt_comp_54d53fa09c55
