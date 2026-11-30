-- Prove2me | Theorems.hex_6c.hex_25.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_C2ConvergencePullback_tendstoUniformlyOn_bilin_65123b11e572
-- name    : P2M_GroundTheory_Heights__Heights_AnalyticLimit_C2ConvergencePullback_tendstoUniformlyOn_bilin_65123b11e572
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T08:35:04.207044+00:00
-- url     : https://prove2.me/theorems/6c25a8e6-958d-5bb9-9141-e918576ef75a
-- title:
--   P2 M Ground Theory Heights  Heights Analytic Limit C2 Convergence Pullback tendsto Uniformly On bilin 65123b11e572: P2 M Ground Theory Heights  Heights Analytic Limit C2 Convergence Pullback tendsto U
-- statement:
--   The P2 M Ground Theory Heights  Heights Analytic Limit C2 Convergence Pullback tendsto Uniformly On bilin 65123b11e572 construction uses the P2 M Ground Theory Heights  Heights Analytic Limit C2 Convergence Pullback tendsto Uniformly On bilin 65123b11e572 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/AnalyticLimit/TendstoLocallyUniformlyOnOfNhds.lean#L15-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/AnalyticLimit/TendstoLocallyUniformlyOnOfNhds.lean#L15-L35

import Mathlib
import Definitions.hex_1f.hex_21.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_StatementsPullback
import Definitions.hex_d5.hex_0a.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_TendstoLocallyUniformlyOnOfNhds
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
open Filter Topology Set ContinuousLinearMap
open scoped ContDiff
open ReciprocityTheory.AnForm.M (FinHolAtlas HoloMap)
noncomputable section
open GroundTheory.Heights₂.Heights.AnalyticLimit.C2ConvergencePullback

theorem P2M_GroundTheory_Heights__Heights_AnalyticLimit_C2ConvergencePullback_tendstoUniformlyOn_bilin_65123b11e572 {α ι P Q R : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup Q] [NormedSpace ℝ Q] [NormedAddCommGroup R] [NormedSpace ℝ R]
    (β : P →L[ℝ] Q →L[ℝ] R) {F : ι → α → P} {G : α → P} {p : Filter ι} {S : Set α}
    (h : TendstoUniformlyOn F G p S) (b : α → Q) (M : ℝ) (hb : ∀ y ∈ S, ‖b y‖ ≤ M) :
    TendstoUniformlyOn (fun t y => β (F t y) (b y)) (fun y => β (G y) (b y)) p S := by sorry

alias «GroundTheory».«Heights₂».«Heights».«AnalyticLimit».«C2ConvergencePullback».«tendstoUniformlyOn_bilin» := P2M_GroundTheory_Heights__Heights_AnalyticLimit_C2ConvergencePullback_tendstoUniformlyOn_bilin_65123b11e572
